import AffineRigidity.FlipHierarchy
import Mathlib.LinearAlgebra.Projectivization.Cardinality

set_option linter.unusedSectionVars false

/-!
# Complete Theorem 3.4 — Universal Flip Hierarchy (`Affine_Rigidity_v2_1.pdf`)

Closes every remaining clause of Theorem 3.4:
1. **Ambient Allowed Direction Set & Equality Characterization**:
   Defines `IsType0Dir`, `IsTypePosDir`, `allowedType0Dirs`, `allowedTypePosDirs`, and
   `allowedDirs` purely from the evaluation pattern on an ordered tuple `rs` (independent
   of any presentation `A` or refill assignment). Proves exact cardinalities
   `(allowedTypePosDirs rs j).card = q^(d - k)`, `(allowedType0Dirs rs).card = N_{d-k}(q)`,
   and `(allowedDirs rs).card = n_k(d, q)` including the boundary case `k = d`.
   Proves `A.dirs ⊆ allowedDirs rs` and `A.dirs.card = n_k(d, q) ↔ A.dirs = allowedDirs rs`.
2. **Exact Shifted-Cycle Flip Characterization**:
   Uses the reusable block-image lemmas for `shiftedCycleIso` together with admissibility
   to prove `C_iso.isFlipped d ↔ ¬ IsType0Dir rs d` (equivalently `∃ j hj, IsTypePosDir rs j hj d`).
   Under the nonempty-positive-type assumption, proves `C_iso.flippedRefills = rs.toFinset`.
3. **Suffix-Cycle Theorem**:
   Proves every nonempty suffix `rs.drop j` (`j < rs.length`) satisfies `SatisfiesHierarchyTyping`,
   converts Types `0, ..., j` into Type `0` and Types `j + 1, ..., k` into Types `1, ..., k - j`,
   constructs `suffixCycleIso`, identifies its exact flipped directions and refills, and treats
   the empty suffix (`[]`) explicitly as the identity isomorphism `BlockIso.refl A`.
4. **Universal Sharpness**:
   For every admissible `(K, V)` and every `1 ≤ k ≤ d` (explicitly covering `k = 1` and `k = d`),
   constructs an extremal presentation of exact cardinality `n_k(d, q)` admitting a shifted
   `(k + 1)`-cycle isomorphism with exact flipped refill count `k`.
5. **Consolidated Theorem 3.4**:
   `universal_flip_hierarchy`, `universal_flip_hierarchy_converse`, and
   `universal_flip_hierarchy_sharpness` assemble every clause of Theorem 3.4 in one place.
-/

namespace AffineRigidity

open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V] [DecidableEq V]

section AllowedDirections

/-- Finite instance for `Module.Dual K V` when `K` and `V` are finite. -/
lemma finite_dual : Finite (Module.Dual K V) :=
  Finite.of_injective (fun f : Module.Dual K V => (f : V → K)) DFunLike.coe_injective

/-- Finite instance for `Direction K V = ℙ(V*)` when `K` and `V` are finite. -/
noncomputable def fintypeDirection : Fintype (Direction K V) := by
  haveI : Finite (Module.Dual K V) := finite_dual
  exact Fintype.ofFinite (Direction K V)

/-- Ambient evaluation pattern for Type `0`: `d` vanishes on every entry of `rs`.
    Depends purely on the evaluation pattern of `d` on `rs` (representative-invariant). -/
def IsType0Dir (rs : List (Nonzero V)) (d : Direction K V) : Prop :=
  ∀ r ∈ rs, d.rep r.val = 0

/-- Ambient evaluation pattern for Type `j + 1` (`j < rs.length`):
    `(d(r₀), ..., d(r_{k-1})) = u · (1^{j+1}, 0^{k-j-1})` for some `u ∈ Kˣ`.
    Depends purely on the evaluation pattern of `d` on `rs` (representative-invariant). -/
def IsTypePosDir (rs : List (Nonzero V)) (j : ℕ) (hj : j < rs.length) (d : Direction K V) : Prop :=
  d.rep (rs[j]).val ≠ 0 ∧
  (∀ (i : ℕ) (hi : i < rs.length), i ≤ j → d.rep (rs[i]).val = d.rep (rs[j]).val) ∧
  (∀ (i : ℕ) (hi : i < rs.length), j < i → d.rep (rs[i]).val = 0)

/-- Representative invariance of `IsType0Dir`. -/
lemma isType0Dir_iff_of_mk {rs : List (Nonzero V)} {f : Module.Dual K V} (hf : f ≠ 0) :
    IsType0Dir rs (Projectivization.mk K f hf) ↔ ∀ r ∈ rs, f r.val = 0 := by
  unfold IsType0Dir
  constructor
  · intro h r hr
    exact (Direction.apply_eq_zero_iff hf rfl r.val).mpr (h r hr)
  · intro h r hr
    exact (Direction.apply_eq_zero_iff hf rfl r.val).mp (h r hr)

/-- Representative invariance of `IsTypePosDir`. -/
lemma isTypePosDir_iff_of_mk {rs : List (Nonzero V)} {j : ℕ} (hj : j < rs.length)
    {f : Module.Dual K V} (hf : f ≠ 0) :
    IsTypePosDir rs j hj (Projectivization.mk K f hf) ↔
      f (rs[j]).val ≠ 0 ∧
      (∀ (i : ℕ) (hi : i < rs.length), i ≤ j → f (rs[i]).val = f (rs[j]).val) ∧
      (∀ (i : ℕ) (hi : i < rs.length), j < i → f (rs[i]).val = 0) := by
  unfold IsTypePosDir
  constructor
  · rintro ⟨hne, hle, hgt⟩
    refine ⟨?_, ?_, ?_⟩
    · intro h0; exact hne ((Direction.apply_eq_zero_iff hf rfl _).mp h0)
    · intro i hi hij; exact (Direction.apply_eq_iff hf rfl _ _).mpr (hle i hi hij)
    · intro i hi hji; exact (Direction.apply_eq_zero_iff hf rfl _).mpr (hgt i hi hji)
  · rintro ⟨hne, hle, hgt⟩
    refine ⟨?_, ?_, ?_⟩
    · intro h0; exact hne ((Direction.apply_eq_zero_iff hf rfl _).mpr h0)
    · intro i hi hij; exact (Direction.apply_eq_iff hf rfl _ _).mp (hle i hi hij)
    · intro i hi hji; exact (Direction.apply_eq_zero_iff hf rfl _).mp (hgt i hi hji)

/-- Type 0 and any positive type are mutually exclusive. -/
lemma not_isTypePosDir_of_isType0Dir {rs : List (Nonzero V)} {d : Direction K V}
    (h0 : IsType0Dir rs d) {j : ℕ} (hj : j < rs.length) :
    ¬ IsTypePosDir rs j hj d :=
  fun hpos => hpos.1 (h0 _ (List.getElem_mem hj))

/-- Distinct positive types are mutually exclusive. -/
lemma eq_of_isTypePosDir {rs : List (Nonzero V)} {d : Direction K V}
    {j₁ j₂ : ℕ} (h₁ : j₁ < rs.length) (h₂ : j₂ < rs.length)
    (hp₁ : IsTypePosDir rs j₁ h₁ d) (hp₂ : IsTypePosDir rs j₂ h₂ d) :
    j₁ = j₂ := by
  refine Classical.byContradiction fun hne => ?_
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hp₂.1 (hp₁.2.2 j₂ h₂ hlt)
  · exact hp₁.1 (hp₂.2.2 j₁ h₁ hgt)

/-- Ambient `Finset` of all Type-0 projective directions for `rs`. -/
noncomputable def allowedType0Dirs (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Module K V] [FiniteDimensional K V] (rs : List (Nonzero V)) : Finset (Direction K V) :=
  letI : Fintype (Direction K V) := fintypeDirection
  Finset.univ.filter (fun d => IsType0Dir rs d)

/-- Ambient `Finset` of all Type-`(j + 1)` projective directions for `rs`. -/
noncomputable def allowedTypePosDirs (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Module K V] [FiniteDimensional K V] (rs : List (Nonzero V)) (j : Fin rs.length) :
    Finset (Direction K V) :=
  letI : Fintype (Direction K V) := fintypeDirection
  Finset.univ.filter (fun d => IsTypePosDir rs j.val j.isLt d)

/-- Complete ambient `Finset` of all allowed projective directions for `rs`
    (Type 0 together with every Type `j + 1` for `j < rs.length`). -/
noncomputable def allowedDirs (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Module K V] [FiniteDimensional K V] (rs : List (Nonzero V)) : Finset (Direction K V) :=
  letI : Fintype (Direction K V) := fintypeDirection
  Finset.univ.filter (fun d =>
    IsType0Dir rs d ∨ ∃ (j : ℕ) (hj : j < rs.length), IsTypePosDir rs j hj d)

lemma mem_allowedType0Dirs {rs : List (Nonzero V)} {d : Direction K V} :
    d ∈ allowedType0Dirs K rs ↔ IsType0Dir rs d := by
  unfold allowedType0Dirs
  simp

lemma mem_allowedTypePosDirs {rs : List (Nonzero V)} {j : Fin rs.length} {d : Direction K V} :
    d ∈ allowedTypePosDirs K rs j ↔ IsTypePosDir rs j.val j.isLt d := by
  unfold allowedTypePosDirs
  simp

lemma mem_allowedDirs {rs : List (Nonzero V)} {d : Direction K V} :
    d ∈ allowedDirs K rs ↔
      IsType0Dir rs d ∨ ∃ (j : ℕ) (hj : j < rs.length), IsTypePosDir rs j hj d := by
  unfold allowedDirs
  simp

/-- Exact cardinality of Type-`(j + 1)` allowed directions: `q^(d - k)` (valid for all `k ≤ d`,
    including `k = d` where `q^0 = 1`). -/
theorem card_allowedTypePosDirs {rs : List (Nonzero V)}
    (hli : LinearIndependent K (fun i : Fin rs.length => (rs[i.val]).val))
    (j : Fin rs.length) :
    (allowedTypePosDirs K rs j).card = (Fintype.card K) ^ (Module.finrank K V - rs.length) := by
  haveI : Finite (Module.Dual K V) := finite_dual
  haveI : Fintype (Module.Dual K V) := Fintype.ofFinite _
  let v : Fin rs.length → V := fun i => (rs[i.val]).val
  let y : Fin rs.length → K := fun i => if i.val ≤ j.val then 1 else 0
  rw [← card_filter_evalAtTuple (v := v) hli y]
  symm
  -- Bijection between normalized functionals in `evalAtTuple⁻¹(y)` and `allowedTypePosDirs rs j`
  refine Finset.card_bij
    (fun φ (hφ : φ ∈ Finset.univ.filter (fun ψ : Module.Dual K V => evalAtTuple (K := K) v ψ = y)) =>
      Projectivization.mk K φ (by
        intro h0
        have heval := (Finset.mem_filter.mp hφ).2
        have hjval := congrFun heval j
        simp only [evalAtTuple, LinearMap.coe_mk, AddHom.coe_mk, h0, LinearMap.zero_apply,
          y, le_refl, ↓reduceIte] at hjval
        exact zero_ne_one hjval)) ?_ ?_ ?_
  · intro φ hφ
    rw [mem_allowedTypePosDirs, isTypePosDir_iff_of_mk]
    have heval : ∀ i : Fin rs.length, φ (rs[i.val]).val = if i.val ≤ j.val then 1 else 0 := by
      intro i
      simpa [evalAtTuple, v, y] using congrFun (Finset.mem_filter.mp hφ).2 i
    have hφj : φ (rs[j.val]).val = 1 := by simpa using heval j
    refine ⟨by rw [hφj]; exact one_ne_zero, ?_, ?_⟩
    · intro i hi hij
      rw [hφj, heval ⟨i, hi⟩, if_pos hij]
    · intro i hi hji
      rw [heval ⟨i, hi⟩, if_neg (by dsimp; omega)]
  · intro φ₁ hφ₁ φ₂ hφ₂ hmk
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K φ₁ φ₂ _ _).mp hmk
    have h1j : φ₁ (rs[j.val]).val = 1 := by
      simpa [evalAtTuple, v, y] using congrFun (Finset.mem_filter.mp hφ₁).2 j
    have h2j : φ₂ (rs[j.val]).val = 1 := by
      simpa [evalAtTuple, v, y] using congrFun (Finset.mem_filter.mp hφ₂).2 j
    have hcj : (c : K) * φ₂ (rs[j.val]).val = φ₁ (rs[j.val]).val := by
      have := congrFun (congrArg DFunLike.coe hc) (rs[j.val]).val
      simpa [Units.smul_def, smul_eq_mul] using this
    rw [h1j, h2j, mul_one] at hcj
    have hc1 : c = 1 := Units.ext hcj
    simpa [hc1] using hc.symm
  · intro d hd
    rw [mem_allowedTypePosDirs] at hd
    let φ : Module.Dual K V := (d.rep (rs[j.val]).val)⁻¹ • d.rep
    have hφ_mem : φ ∈ Finset.univ.filter (fun ψ : Module.Dual K V => evalAtTuple (K := K) v ψ = y) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      ext i
      simp only [evalAtTuple, LinearMap.coe_mk, AddHom.coe_mk, φ, LinearMap.smul_apply,
        smul_eq_mul, v, y]
      by_cases hij : i.val ≤ j.val
      · rw [if_pos hij, hd.2.1 i.val i.isLt hij, inv_mul_cancel₀ hd.1]
      · rw [if_neg hij, hd.2.2 i.val i.isLt (by omega), mul_zero]
    refine ⟨φ, hφ_mem, ?_⟩
    conv_rhs => rw [← Projectivization.mk_rep d]
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (d.rep (rs[j.val]).val)⁻¹ (inv_ne_zero hd.1), rfl⟩

/-- Exact cardinality of Type-`0` allowed directions: `N_{d-k}(q)` (valid for all `k ≤ d`,
    including `k = d` where `N_0(q) = 0`). -/
theorem card_allowedType0Dirs {rs : List (Nonzero V)}
    (hli : LinearIndependent K (fun i : Fin rs.length => (rs[i.val]).val)) :
    (allowedType0Dirs K rs).card = Nproj (Fintype.card K) (Module.finrank K V - rs.length) := by
  haveI : Finite (Module.Dual K V) := finite_dual
  haveI : Fintype (Module.Dual K V) := Fintype.ofFinite _
  let v : Fin rs.length → V := fun i => (rs[i.val]).val
  set K0 := (Finset.univ.filter (fun φ : Module.Dual K V => evalAtTuple (K := K) v φ = 0)).erase 0
  have hK0_card : K0.card = (Fintype.card K) ^ (Module.finrank K V - rs.length) - 1 := by
    have h0mem : (0 : Module.Dual K V) ∈
        Finset.univ.filter (fun φ : Module.Dual K V => evalAtTuple (K := K) v φ = 0) := by
      simp [evalAtTuple]; rfl
    rw [Finset.card_erase_of_mem h0mem, card_filter_evalAtTuple (v := v) hli 0]
  have hbij : ((allowedType0Dirs K rs) ×ˢ (Finset.univ : Finset Kˣ)).card = K0.card := by
    refine Finset.card_bij (fun (p : Direction K V × Kˣ) _ => p.2 • p.1.rep) ?_ ?_ ?_
    · rintro ⟨d, c⟩ hp
      simp only [Finset.mem_product, mem_allowedType0Dirs, Finset.mem_univ, and_true] at hp
      simp only [K0, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro h0
        rw [Units.smul_def, smul_eq_zero] at h0
        rcases h0 with hc0 | hd0
        · exact c.ne_zero hc0
        · exact d.rep_nonzero hd0
      · ext i
        simp only [evalAtTuple, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          Units.smul_def, smul_eq_mul, Pi.zero_apply, v]
        rw [hp _ (List.getElem_mem i.isLt), mul_zero]
    · rintro ⟨d₁, c₁⟩ _ ⟨d₂, c₂⟩ _ heq
      dsimp only at heq
      have hd_eq : d₁ = d₂ := by
        refine Classical.byContradiction fun hne => ?_
        apply (Direction.ne_iff_not_exists_smul.mp hne)
        refine ⟨c₂⁻¹ * c₁, ?_⟩
        rw [mul_smul, heq, inv_smul_smul]
      subst hd_eq
      have hc_eq : c₁ = c₂ := by
        obtain ⟨w, hw⟩ : ∃ w : V, d₁.rep w ≠ 0 := by
          refine Classical.byContradiction fun h => ?_
          push_neg at h
          exact d₁.rep_nonzero (LinearMap.ext h)
        have hval := congrFun (congrArg DFunLike.coe heq) w
        simp only [LinearMap.smul_apply, Units.smul_def, smul_eq_mul] at hval
        exact Units.ext (mul_right_cancel₀ hw hval)
      subst hc_eq
      rfl
    · intro φ hφ
      simp only [K0, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hφ
      rcases hφ with ⟨hφ_ne, hφ_ker⟩
      let d : Direction K V := Projectivization.mk K φ hφ_ne
      obtain ⟨c, hc⟩ := Direction.exists_unit_smul_rep (d := d) hφ_ne rfl
      refine ⟨(d, c), ?_, hc⟩
      simp only [Finset.mem_product, mem_allowedType0Dirs, Finset.mem_univ, and_true]
      rw [isType0Dir_iff_of_mk hφ_ne]
      intro r hr
      rcases List.getElem_of_mem hr with ⟨i, hi, rfl⟩
      simpa [evalAtTuple, v] using congrFun hφ_ker ⟨i, hi⟩
  rw [Finset.card_product, Finset.card_univ, Fintype.card_units, hK0_card] at hbij
  unfold Nproj
  have hq1 : 0 < Fintype.card K - 1 := by
    have h2 : 1 < Fintype.card K := Fintype.one_lt_card
    omega
  rw [← hbij, Nat.mul_div_cancel _ hq1]

/-- **Phase 1.1 (Exact Ambient Cardinality)**:
    For any linearly independent ordered tuple `rs` of length `k` (`0 ≤ k ≤ d`, including `k = d`),
    `(allowedDirs rs).card = n_k(d, q) = k * q^(d - k) + N_{d-k}(q)`. -/
theorem card_allowedDirs {rs : List (Nonzero V)}
    (hli : LinearIndependent K (fun i : Fin rs.length => (rs[i.val]).val)) :
    (allowedDirs K rs).card = nBound (Module.finrank K V) (Fintype.card K) rs.length := by
  have hunion : allowedDirs K rs = allowedType0Dirs K rs ∪
      (Finset.univ : Finset (Fin rs.length)).biUnion (fun j => allowedTypePosDirs K rs j) := by
    ext d
    simp only [mem_allowedDirs, Finset.mem_union, mem_allowedType0Dirs, Finset.mem_biUnion,
      Finset.mem_univ, true_and, mem_allowedTypePosDirs]
    constructor
    · rintro (h0 | ⟨j, hj, hp⟩)
      · exact Or.inl h0
      · exact Or.inr ⟨⟨j, hj⟩, hp⟩
    · rintro (h0 | ⟨j, hp⟩)
      · exact Or.inl h0
      · exact Or.inr ⟨j.val, j.isLt, hp⟩
  have hdisj0 : Disjoint (allowedType0Dirs K rs)
      ((Finset.univ : Finset (Fin rs.length)).biUnion (fun j => allowedTypePosDirs K rs j)) := by
    rw [Finset.disjoint_left]
    intro d h0 hp
    rw [mem_allowedType0Dirs] at h0
    rcases Finset.mem_biUnion.mp hp with ⟨j, _, hj⟩
    rw [mem_allowedTypePosDirs] at hj
    exact not_isTypePosDir_of_isType0Dir h0 j.isLt hj
  have hdisj_pos : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin rs.length)))
      (fun j : Fin rs.length => allowedTypePosDirs K rs j) := by
    intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro d h1 h2
    rw [mem_allowedTypePosDirs] at h1 h2
    exact hne (Fin.ext (eq_of_isTypePosDir j₁.isLt j₂.isLt h1 h2))
  rw [hunion, Finset.card_union_of_disjoint hdisj0, Finset.card_biUnion hdisj_pos,
    card_allowedType0Dirs hli]
  have hsum : ∑ j : Fin rs.length, (allowedTypePosDirs K rs j).card =
      rs.length * (Fintype.card K) ^ (Module.finrank K V - rs.length) := by
    rw [Finset.sum_congr rfl (fun j _ => card_allowedTypePosDirs hli j),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hsum, nBound, add_comm]

/-- Any presentation obeying `SatisfiesHierarchyTyping A rs` has `A.dirs ⊆ allowedDirs K rs`. -/
lemma dirs_subset_allowedDirs_of_typing {A : Presentation K V} {rs : List (Nonzero V)}
    (htype : SatisfiesHierarchyTyping A rs) :
    A.dirs ⊆ allowedDirs K rs := by
  intro d hd
  rw [mem_allowedDirs]
  rcases htype d hd with h0 | ⟨j, hj, hrf, hle, hgt⟩
  · exact Or.inl h0
  · right
    refine ⟨j, hj, ?_, ?_, hgt⟩
    · rw [← hrf]; exact A.refill_admissible d hd
    · intro i hi hij; rw [← hrf]; exact hle i hi hij

/-- **Phase 1.1 (Containment for any `BlockIso`)**:
    For any `Φ : BlockIso A B` in the admissible regime, `A.dirs ⊆ allowedDirs K (Φ.orderedRefills hAdm)`. -/
theorem BlockIso.dirs_subset_allowedDirs {A B : Presentation K V}
    (Φ : BlockIso A B) (hAdm : Admissible K V) :
    A.dirs ⊆ allowedDirs K (Φ.orderedRefills hAdm) :=
  dirs_subset_allowedDirs_of_typing (Φ.satisfiesHierarchyTyping hAdm)

/-- **Phase 1.1 (Equality Characterization — Theorem 3.4(3))**:
    In the admissible regime, `|D_A| = n_k(d, q)` if and only if `D_A` equals the complete
    ambient allowed direction set `allowedDirs K (Φ.orderedRefills hAdm)`. -/
theorem BlockIso.card_dirs_eq_nBound_iff {A B : Presentation K V}
    (Φ : BlockIso A B) (hAdm : Admissible K V) :
    A.dirs.card = nBound (Module.finrank K V) (Fintype.card K) Φ.flippedRefills.card ↔
      A.dirs = allowedDirs K (Φ.orderedRefills hAdm) := by
  have hlen : (Φ.orderedRefills hAdm).length = Φ.flippedRefills.card :=
    Φ.orderedRefills_length hAdm
  have hcard := card_allowedDirs (Φ.orderedRefills_linearIndependent hAdm)
  rw [hlen] at hcard
  constructor
  · intro heq
    exact Finset.eq_of_subset_of_card_le (Φ.dirs_subset_allowedDirs hAdm) (by omega)
  · intro hdirs
    rw [hdirs, hcard]

end AllowedDirections

section ExactShiftedCycleFlips

/-- **Phase 1.2 (Exact Flipped-Direction Characterization for `shiftedCycleIso`)**:
    In the admissible regime, a retained direction `d ∈ A.dirs` is flipped by
    `C_iso := shiftedCycleIso A hnd hne htype` if and only if `d` is NOT Type `0`
    (equivalently, `d` has positive type `IsTypePosDir rs j hj d`). -/
theorem shiftedCycleIso_isFlipped_iff (A : Presentation K V) (hAdm : Admissible K V)
    {rs : List (Nonzero V)} (hnd : rs.Nodup) (hne : rs ≠ [])
    (htype : SatisfiesHierarchyTyping A rs)
    {d : Direction K V} (hd : d ∈ A.dirs) :
    (shiftedCycleIso A hnd hne htype).isFlipped d ↔ ¬ IsType0Dir rs d := by
  let C_iso := shiftedCycleIso A hnd hne htype
  rcases htype d hd with h0 | ⟨j, hj, hrf, hle, hgt⟩
  · constructor
    · intro hfl
      have hunf : C_iso.isUnflipped d :=
        ⟨d, hd, shiftedCycle_map_padded_type0 A hnd hne htype hd h0⟩
      exact absurd hfl ((C_iso.not_isFlipped_iff_isUnflipped hAdm hd).mpr hunf)
    · intro hnot0
      exact absurd h0 hnot0
  · have hpos : IsTypePosDir rs j hj d :=
      ⟨hrf ▸ A.refill_admissible d hd, fun i hi hij => hrf ▸ hle i hi hij, hgt⟩
    constructor
    · intro _ h0
      exact not_isTypePosDir_of_isType0Dir h0 hj hpos
    · intro _
      refine ⟨d, hd, -(A.refillUnit d hd), ?_⟩
      exact shiftedCycle_map_padded_typePos A hnd hne hd hj hrf hle hgt

/-- Equivalent positive-type form of `shiftedCycleIso_isFlipped_iff`. -/
theorem shiftedCycleIso_isFlipped_iff_pos (A : Presentation K V) (hAdm : Admissible K V)
    {rs : List (Nonzero V)} (hnd : rs.Nodup) (hne : rs ≠ [])
    (htype : SatisfiesHierarchyTyping A rs)
    {d : Direction K V} (hd : d ∈ A.dirs) :
    (shiftedCycleIso A hnd hne htype).isFlipped d ↔
      ∃ (j : ℕ) (hj : j < rs.length), IsTypePosDir rs j hj d := by
  rw [shiftedCycleIso_isFlipped_iff A hAdm hnd hne htype hd]
  rcases htype d hd with h0 | ⟨j, hj, hrf, hle, hgt⟩
  · constructor
    · intro h; exact absurd h0 h
    · rintro ⟨j, hj, hp⟩; exact absurd hp (not_isTypePosDir_of_isType0Dir h0 hj)
  · have hpos : IsTypePosDir rs j hj d :=
      ⟨hrf ▸ A.refill_admissible d hd, fun i hi hij => hrf ▸ hle i hi hij, hgt⟩
    exact ⟨fun _ => ⟨j, hj, hpos⟩, fun _ h0 => not_isTypePosDir_of_isType0Dir h0 hj hpos⟩

/-- Exact set of flipped directions of `shiftedCycleIso`. -/
theorem shiftedCycleIso_flippedDirs (A : Presentation K V) (hAdm : Admissible K V)
    {rs : List (Nonzero V)} (hnd : rs.Nodup) (hne : rs ≠ [])
    (htype : SatisfiesHierarchyTyping A rs) :
    (shiftedCycleIso A hnd hne htype).flippedDirs =
      A.dirs.filter (fun d => ¬ IsType0Dir rs d) := by
  ext d
  simp only [BlockIso.flippedDirs, Finset.mem_filter]
  constructor
  · rintro ⟨hd, hfl⟩
    exact ⟨hd, (shiftedCycleIso_isFlipped_iff A hAdm hnd hne htype hd).mp hfl⟩
  · rintro ⟨hd, hnot0⟩
    exact ⟨hd, (shiftedCycleIso_isFlipped_iff A hAdm hnd hne htype hd).mpr hnot0⟩

/-- **Phase 1.2 (Exact Flipped-Refill Set)**:
    Under the manuscript's condition that every positive type occurs in `A.dirs`,
    the set of distinct flipped refills of `shiftedCycleIso` is exactly `rs.toFinset`
    (with cardinality `rs.length`). -/
theorem shiftedCycleIso_flippedRefills (A : Presentation K V) (hAdm : Admissible K V)
    {rs : List (Nonzero V)} (hnd : rs.Nodup) (hne : rs ≠ [])
    (htype : SatisfiesHierarchyTyping A rs)
    (hnonempty : ∀ (j : ℕ) (hj : j < rs.length), ∃ d ∈ A.dirs, IsTypePosDir rs j hj d) :
    (shiftedCycleIso A hnd hne htype).flippedRefills = rs.toFinset := by
  ext r
  simp only [BlockIso.flippedRefills, Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rw [shiftedCycleIso_flippedDirs A hAdm hnd hne htype] at hd
    simp only [Finset.mem_filter] at hd
    rcases htype d hd.1 with h0 | ⟨j, hj, hrf, _, _⟩
    · exact absurd h0 hd.2
    · rw [hrf]; exact List.getElem_mem hj
  · intro hr
    rcases List.getElem_of_mem hr with ⟨j, hj, rfl⟩
    obtain ⟨d, hdA, hdpos⟩ := hnonempty j hj
    refine ⟨d, ?_, ?_⟩
    · rw [shiftedCycleIso_flippedDirs A hAdm hnd hne htype]
      exact Finset.mem_filter.mpr ⟨hdA, fun h0 => not_isTypePosDir_of_isType0Dir h0 hj hdpos⟩
    · rcases htype d hdA with h0 | ⟨j', hj', hrf, hle, hgt⟩
      · exact absurd hdpos (not_isTypePosDir_of_isType0Dir h0 hj)
      · have hdpos' : IsTypePosDir rs j' hj' d :=
          ⟨hrf ▸ A.refill_admissible d hdA, fun i hi hij => hrf ▸ hle i hi hij, hgt⟩
        have hjj' : j = j' := eq_of_isTypePosDir hj hj' hdpos hdpos'
        subst hjj'
        exact hrf

theorem shiftedCycleIso_card_flippedRefills (A : Presentation K V) (hAdm : Admissible K V)
    {rs : List (Nonzero V)} (hnd : rs.Nodup) (hne : rs ≠ [])
    (htype : SatisfiesHierarchyTyping A rs)
    (hnonempty : ∀ (j : ℕ) (hj : j < rs.length), ∃ d ∈ A.dirs, IsTypePosDir rs j hj d) :
    (shiftedCycleIso A hnd hne htype).flippedRefills.card = rs.length := by
  rw [shiftedCycleIso_flippedRefills A hAdm hnd hne htype hnonempty, List.toFinset_card_of_nodup hnd]

end ExactShiftedCycleFlips

section SuffixCycles

/-- Type conversion for nonempty suffixes `rs.drop j` (`j < rs.length`):
    Types `0, ..., j` become Type `0` for `rs.drop j`. -/
lemma isType0Dir_drop_of_type0 {rs : List (Nonzero V)} {d : Direction K V}
    (h0 : IsType0Dir rs d) (j : ℕ) :
    IsType0Dir (rs.drop j) d := by
  intro r hr
  exact h0 r (List.mem_of_mem_drop hr)

lemma isType0Dir_drop_of_lt {rs : List (Nonzero V)} {d : Direction K V}
    {m j : ℕ} (hm : m < rs.length) (hmj : m < j)
    (hp : IsTypePosDir rs m hm d) :
    IsType0Dir (rs.drop j) d := by
  intro r hr
  rcases List.getElem_of_mem hr with ⟨i, hi, rfl⟩
  have hij : j + i < rs.length := by simp at hi; omega
  rw [List.getElem_drop]
  exact hp.2.2 (j + i) hij (by omega)

/-- Type conversion for nonempty suffixes `rs.drop j` (`j < rs.length`):
    Type `m + 1` with `j ≤ m` becomes Type `(m - j) + 1` for `rs.drop j`. -/
lemma isTypePosDir_drop_of_le {rs : List (Nonzero V)} {d : Direction K V}
    {m j : ℕ} (hm : m < rs.length) (hjm : j ≤ m)
    (hp : IsTypePosDir rs m hm d) :
    IsTypePosDir (rs.drop j) (m - j) (by simp; omega) d := by
  have hm_eq : j + (m - j) = m := by omega
  have hget : (rs.drop j)[m - j]'(by simp; omega) = rs[m] := by
    rw [List.getElem_drop]
    congr 1
  refine ⟨?_, ?_, ?_⟩
  · rw [hget]; exact hp.1
  · intro i hi him
    rw [hget, List.getElem_drop]
    exact hp.2.1 (j + i) (by simp at hi; omega) (by omega)
  · intro i hi hmi
    rw [List.getElem_drop]
    exact hp.2.2 (j + i) (by simp at hi; omega) (by omega)

/-- **Phase 1.3 (Suffix Hierarchy Typing)**:
    If `A` satisfies `SatisfiesHierarchyTyping A rs`, then for every `j < rs.length`,
    `A` satisfies `SatisfiesHierarchyTyping A (rs.drop j)`. -/
theorem satisfiesHierarchyTyping_drop {A : Presentation K V} {rs : List (Nonzero V)}
    (htype : SatisfiesHierarchyTyping A rs) {j : ℕ} (hj : j < rs.length) :
    SatisfiesHierarchyTyping A (rs.drop j) := by
  intro d hd
  rcases htype d hd with h0 | ⟨m, hm, hrf, hle, hgt⟩
  · exact Or.inl (isType0Dir_drop_of_type0 h0 j)
  · have hp : IsTypePosDir rs m hm d :=
      ⟨hrf ▸ A.refill_admissible d hd, fun i hi him => hrf ▸ hle i hi him, hgt⟩
    by_cases hmj : m < j
    · exact Or.inl (isType0Dir_drop_of_lt hm hmj hp)
    · right
      have hjm : j ≤ m := by omega
      have hdrop_pos := isTypePosDir_drop_of_le hm hjm hp
      have hget : (rs.drop j)[m - j]'(by simp; omega) = rs[m] := by
        rw [List.getElem_drop]; congr 1; omega
      refine ⟨m - j, by simp; omega, hrf.trans hget.symm, ?_, hdrop_pos.2.2⟩
      intro i hi him
      rw [hrf, ← hget]
      exact hdrop_pos.2.1 i hi him

/-- **Phase 1.3 (Nonempty Suffix-Cycle Isomorphism)**:
    For every `j < rs.length`, the nonempty suffix `rs.drop j` yields a `BlockIso`
    `suffixCycleIso A hnd htype hj`. -/
noncomputable def suffixCycleIso (A : Presentation K V)
    {rs : List (Nonzero V)} (hnd : rs.Nodup) (htype : SatisfiesHierarchyTyping A rs)
    {j : ℕ} (hj : j < rs.length) :
    BlockIso A (A.transportByCycle (hnd.drop)
      (by intro h; have := congrArg List.length h; simp at this; omega)
      (satisfiesHierarchyTyping_drop htype hj)) :=
  shiftedCycleIso A (hnd.drop)
    (by intro h; have := congrArg List.length h; simp at this; omega)
    (satisfiesHierarchyTyping_drop htype hj)

/-- **Phase 1.3 (Exact Flipped Directions of Suffix Cycle)**:
    A retained direction `d ∈ A.dirs` flips under `suffixCycleIso` (`j < rs.length`)
    iff `d` has original Type `m + 1` with `j ≤ m`. -/
theorem suffixCycleIso_isFlipped_iff (A : Presentation K V) (hAdm : Admissible K V)
    {rs : List (Nonzero V)} (hnd : rs.Nodup) (htype : SatisfiesHierarchyTyping A rs)
    {j : ℕ} (hj : j < rs.length) {d : Direction K V} (hd : d ∈ A.dirs) :
    (suffixCycleIso A hnd htype hj).isFlipped d ↔
      ∃ (m : ℕ) (hm : m < rs.length), j ≤ m ∧ IsTypePosDir rs m hm d := by
  unfold suffixCycleIso
  rw [shiftedCycleIso_isFlipped_iff A hAdm _ _ _ hd]
  rcases htype d hd with h0 | ⟨m, hm, hrf, hle, hgt⟩
  · constructor
    · intro h; exact absurd (isType0Dir_drop_of_type0 h0 j) h
    · rintro ⟨m, hm, _, hp⟩; exact absurd hp (not_isTypePosDir_of_isType0Dir h0 hm)
  · have hp : IsTypePosDir rs m hm d :=
      ⟨hrf ▸ A.refill_admissible d hd, fun i hi him => hrf ▸ hle i hi him, hgt⟩
    by_cases hmj : m < j
    · constructor
      · intro h; exact absurd (isType0Dir_drop_of_lt hm hmj hp) h
      · rintro ⟨m', hm', hjm', hp'⟩
        have := eq_of_isTypePosDir hm hm' hp hp'
        omega
    · have hjm : j ≤ m := by omega
      constructor
      · intro _; exact ⟨m, hm, hjm, hp⟩
      · intro _ h0drop
        have hp_drop := isTypePosDir_drop_of_le hm hjm hp
        exact not_isTypePosDir_of_isType0Dir h0drop (by simp; omega) hp_drop

/-- **Phase 1.3 (Exact Flipped Refill Set of Suffix Cycle)**:
    When every positive type occurs in `A.dirs`, the flipped refill set of `suffixCycleIso`
    for `j < rs.length` is exactly `(rs.drop j).toFinset`. -/
theorem suffixCycleIso_flippedRefills (A : Presentation K V) (hAdm : Admissible K V)
    {rs : List (Nonzero V)} (hnd : rs.Nodup) (htype : SatisfiesHierarchyTyping A rs)
    {j : ℕ} (hj : j < rs.length)
    (hnonempty : ∀ (m : ℕ) (hm : m < rs.length), ∃ d ∈ A.dirs, IsTypePosDir rs m hm d) :
    (suffixCycleIso A hnd htype hj).flippedRefills = (rs.drop j).toFinset := by
  unfold suffixCycleIso
  apply shiftedCycleIso_flippedRefills A hAdm
  intro i hi
  have hm : j + i < rs.length := by simp at hi; omega
  obtain ⟨d, hdA, hdpos⟩ := hnonempty (j + i) hm
  refine ⟨d, hdA, ?_⟩
  have hconv := isTypePosDir_drop_of_le hm (Nat.le_add_right j i) hdpos
  simpa [Nat.add_sub_cancel_left] using hconv

/-- **Phase 1.3 (Empty Suffix = Identity)**:
    The empty suffix `[]` induces `shiftedCycleV [] = 1`, `shiftedCycle List.nodup_nil = 1`,
    and the unflipped identity isomorphism `BlockIso.refl A` with empty flipped directions
    and empty flipped refills. -/
theorem empty_suffix_is_identity (A : Presentation K V) (hAdm : Admissible K V) :
    shiftedCycleV ([] : List (Nonzero V)) = 1 ∧
    shiftedCycle (V := V) List.nodup_nil = Equiv.refl (Nonzero V) ∧
    (BlockIso.refl A).IsUnflippedIso ∧
    (BlockIso.refl A).flippedRefills = ∅ := by
  have hunf : (BlockIso.refl A).IsUnflippedIso := by
    rw [BlockIso.IsUnflippedIso, Finset.eq_empty_iff_forall_not_mem]
    intro d hd
    simp only [BlockIso.flippedDirs, Finset.mem_filter] at hd
    have hu : (BlockIso.refl A).isUnflipped d :=
      ⟨d, hd.1, by ext x; simp [BlockIso.mapBlock, BlockIso.refl]⟩
    exact ((BlockIso.refl A).not_isFlipped_iff_isUnflipped hAdm hd.1).mpr hu hd.2
  refine ⟨rfl, ?_, hunf, ?_⟩
  · ext x; rfl
  · rw [BlockIso.flippedRefills, BlockIso.IsUnflippedIso] at *
    rw [hunf]
    simp

end SuffixCycles

section UniversalSharpness

/-- Canonical linearly independent list of `k` nonzero vectors in `V` (`k ≤ dim_K V`). -/
noncomputable def stdIndepTuple (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {k : ℕ} (hkd : k ≤ Module.finrank K V) : List (Nonzero V) :=
  let b := Module.finBasis K V
  (List.finRange k).map (fun i =>
    ⟨b ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkd⟩, b.ne_zero _⟩)

lemma stdIndepTuple_length {k : ℕ} (hkd : k ≤ Module.finrank K V) :
    (stdIndepTuple K V hkd).length = k := by
  simp [stdIndepTuple]

lemma stdIndepTuple_linearIndependent {k : ℕ} (hkd : k ≤ Module.finrank K V) :
    LinearIndependent K (fun i : Fin (stdIndepTuple K V hkd).length =>
      ((stdIndepTuple K V hkd)[i.val]).val) := by
  let b := Module.finBasis K V
  let emb : Fin (stdIndepTuple K V hkd).length → Fin (Module.finrank K V) :=
    fun i => ⟨i.val, by
      have hi : i.val < (stdIndepTuple K V hkd).length := i.isLt
      have hlen : (stdIndepTuple K V hkd).length = k := stdIndepTuple_length hkd
      omega⟩
  have hemb_inj : Function.Injective emb := by
    intro i₁ i₂ h
    exact Fin.ext (by simpa [emb] using congrArg Fin.val h)
  have hcomp : (fun i : Fin (stdIndepTuple K V hkd).length =>
      ((stdIndepTuple K V hkd)[i.val]).val) = b ∘ emb := by
    funext i
    simp [stdIndepTuple, emb, b]
  rw [hcomp]
  exact b.linearIndependent.comp emb hemb_inj

lemma stdIndepTuple_nodup {k : ℕ} (hkd : k ≤ Module.finrank K V) :
    (stdIndepTuple K V hkd).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i₁ i₂ h
  have hli := stdIndepTuple_linearIndependent (K := K) (V := V) hkd
  exact hli.injective (congrArg Subtype.val h)

/-- Helper: every projective direction `d` admits some nonzero vector `x ∈ X` with `d.rep x ≠ 0`. -/
private lemma exists_nonzero_not_ker (d : Direction K V) :
    ∃ x : Nonzero V, d.rep x.val ≠ 0 := by
  obtain ⟨v, hv⟩ := d.rep_surjective 1
  have hv0 : v ≠ 0 := fun h => by rw [h, map_zero] at hv; exact zero_ne_one hv
  exact ⟨⟨v, hv0⟩, by rw [hv]; exact one_ne_zero⟩

/-- Extremal presentation attaining `n_k(d, q)` for any linearly independent tuple `rs` of length
    `k ≥ 1`: retains the entire ambient set `allowedDirs rs`, assigns forced refill `rs[j]` on
    every Type-`(j + 1)` direction, and assigns an arbitrary admissible refill on Type `0`. -/
noncomputable def extremalPresentation {rs : List (Nonzero V)} (hne : rs ≠ [])
    (hli : LinearIndependent K (fun i : Fin rs.length => (rs[i.val]).val)) :
    Presentation K V where
  dirs := allowedDirs K rs
  dirs_nonempty := by
    have h0lt : 0 < rs.length := List.length_pos_of_ne_nil hne
    have hpos_card : 0 < (allowedTypePosDirs K rs ⟨0, h0lt⟩).card := by
      rw [card_allowedTypePosDirs hli ⟨0, h0lt⟩]
      exact pow_pos Fintype.card_pos _
    rcases Finset.card_pos.mp hpos_card with ⟨d, hd⟩
    rw [mem_allowedTypePosDirs] at hd
    exact ⟨d, mem_allowedDirs.mpr (Or.inr ⟨0, h0lt, hd⟩)⟩
  refill d :=
    if h : ∃ (j : ℕ) (hj : j < rs.length), IsTypePosDir rs j hj d then
      rs[Classical.choose h]'(Classical.choose (Classical.choose_spec h))
    else
      Classical.choose (exists_nonzero_not_ker d)
  refill_admissible d _ := by
    by_cases h : ∃ (j : ℕ) (hj : j < rs.length), IsTypePosDir rs j hj d
    · simp only [dif_pos h]
      exact (Classical.choose_spec (Classical.choose_spec h)).1
    · simp only [dif_neg h]
      exact Classical.choose_spec (exists_nonzero_not_ker d)

lemma extremalPresentation_satisfiesTyping {rs : List (Nonzero V)} (hne : rs ≠ [])
    (hli : LinearIndependent K (fun i : Fin rs.length => (rs[i.val]).val)) :
    SatisfiesHierarchyTyping (extremalPresentation hne hli) rs := by
  intro d hd
  simp only [extremalPresentation, mem_allowedDirs] at hd
  rcases hd with h0 | ⟨j, hj, hp⟩
  · exact Or.inl h0
  · right
    have hex : ∃ (j' : ℕ) (hj' : j' < rs.length), IsTypePosDir rs j' hj' d := ⟨j, hj, hp⟩
    have hj_eq : Classical.choose hex = j :=
      eq_of_isTypePosDir _ hj (Classical.choose_spec (Classical.choose_spec hex)) hp
    have hrf : (extremalPresentation hne hli).refill d = rs[j] := by
      change (if h : _ then _ else _) = rs[j]
      rw [dif_pos hex]
      congr 1
    refine ⟨j, hj, hrf, ?_, hp.2.2⟩
    intro i hi hij
    rw [hrf]
    exact hp.2.1 i hi hij

lemma extremalPresentation_pos_nonempty {rs : List (Nonzero V)} (hne : rs ≠ [])
    (hli : LinearIndependent K (fun i : Fin rs.length => (rs[i.val]).val))
    (j : ℕ) (hj : j < rs.length) :
    ∃ d ∈ (extremalPresentation hne hli).dirs, IsTypePosDir rs j hj d := by
  have hpos_card : 0 < (allowedTypePosDirs K rs ⟨j, hj⟩).card := by
    rw [card_allowedTypePosDirs hli ⟨j, hj⟩]
    exact pow_pos Fintype.card_pos _
  rcases Finset.card_pos.mp hpos_card with ⟨d, hd⟩
  rw [mem_allowedTypePosDirs] at hd
  exact ⟨d, mem_allowedDirs.mpr (Or.inr ⟨j, hj, hd⟩), hd⟩

/-- **Phase 1.4 (Universal Sharpness — Attainment of `n_k(d, q)` for all `1 ≤ k ≤ d`)**:
    For every admissible finite field `K` and finite-dimensional `V` (`d = dim_K V`)
    and every `1 ≤ k ≤ d` (explicitly covering `k = 1` and `k = d`), there exist
    presentations `A, B` and a shifted `(k + 1)`-cycle isomorphism `Φ : BlockIso A B`
    with `|D_A| = n_k(d, q)` and exactly `k` distinct flipped refills. -/
theorem universal_flip_hierarchy_sharpness (hAdm : Admissible K V)
    {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ Module.finrank K V) :
    ∃ (A B : Presentation K V) (Φ : BlockIso A B),
      A.dirs.card = nBound (Module.finrank K V) (Fintype.card K) k ∧
      Φ.flippedRefills.card = k := by
  let rs := stdIndepTuple K V hkd
  have hlen : rs.length = k := stdIndepTuple_length hkd
  have hne : rs ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  have hnd : rs.Nodup := stdIndepTuple_nodup hkd
  have hli := stdIndepTuple_linearIndependent (K := K) (V := V) hkd
  let A := extremalPresentation hne hli
  have htype := extremalPresentation_satisfiesTyping hne hli
  let B := A.transportByCycle hnd hne htype
  let Φ := shiftedCycleIso A hnd hne htype
  refine ⟨A, B, Φ, ?_, ?_⟩
  · change (allowedDirs K rs).card = nBound (Module.finrank K V) (Fintype.card K) k
    rw [card_allowedDirs hli, hlen]
  · rw [shiftedCycleIso_card_flippedRefills A hAdm hnd hne htype
      (extremalPresentation_pos_nonempty hne hli), hlen]

/-- Explicit boundary specialization at `k = 1` (`n_1(d, q) = N_d(q)`). -/
theorem sharpness_k_eq_one (hAdm : Admissible K V) :
    ∃ (A B : Presentation K V) (Φ : BlockIso A B),
      A.dirs.card = nBound (Module.finrank K V) (Fintype.card K) 1 ∧
      Φ.flippedRefills.card = 1 :=
  universal_flip_hierarchy_sharpness hAdm le_rfl (by have := admissible_three_le_dim hAdm; omega)

/-- Explicit boundary specialization at `k = d` (`n_d(d, q) = d`). -/
theorem sharpness_k_eq_dim (hAdm : Admissible K V) :
    ∃ (A B : Presentation K V) (Φ : BlockIso A B),
      A.dirs.card = nBound (Module.finrank K V) (Fintype.card K) (Module.finrank K V) ∧
      Φ.flippedRefills.card = Module.finrank K V :=
  universal_flip_hierarchy_sharpness hAdm (by have := admissible_three_le_dim hAdm; omega) le_rfl

end UniversalSharpness

section ConsolidatedTheorem34

/-- **Consolidated Theorem 3.4 (Universal Flip Hierarchy — Forward & Factorization)**
    Unites every clause of Theorem 3.4(1)–(4) of `Affine_Rigidity_v2_1.pdf` in the full
    admissible regime `(q ≥ 3 ∧ d ≥ 3) ∨ (q = 2 ∧ d ≥ 4)` for any `Φ : BlockIso A B`
    with `k = |Φ.flippedRefills| ≥ 1`:
    1. Canonical ordering `rs = Φ.orderedRefills hAdm` (`rs.length = k`), strict nesting
       `A(r_j) ⊊ A(r_i)` (`i < j`), nonemptiness `A(r_i).Nonempty`, uniqueness of ordering,
       linear independence of `rs` over `K` in every characteristic, and `k ≤ dim_K V`.
    2. Disjoint `(k + 1)`-type classification (`IsType0Dir` unflipped; `IsTypePosDir` flipped
       with uniquely forced refill `t_f = r_j`), with every positive type nonempty in `A.dirs`.
    3. Ambient containment `A.dirs ⊆ allowedDirs rs`, sharp density bound `n ≤ n_k(d, q)`,
       equality iff `A.dirs = allowedDirs rs`, and monotonicity `n ≤ n_m(d, q)` for all `1 ≤ m ≤ k`.
    4. Shifted `(k + 1)`-cycle `C_iso` realizing precisely `Φ.flippedDirs` and `Φ.flippedRefills`,
       suffix-cycle isomorphisms for every nonempty suffix `rs.drop j` (`j < k`), and unique
       factorization `Φ = Ψ ∘ C_iso` with `Ψ` unflipped (uniqueness with respect to the
       canonical tuple of actual flipped refills of `Φ`). -/
theorem universal_flip_hierarchy {A B : Presentation K V}
    (Φ : BlockIso A B) (hAdm : Admissible K V)
    (hk : Φ.flippedRefills.Nonempty) :
    let rs := Φ.orderedRefills hAdm
    let k := Φ.flippedRefills.card
    let hnd := Φ.orderedRefills_nodup hAdm
    let hne : rs ≠ [] := by
      intro h
      have h0 : Φ.flippedRefills.card = 0 := by
        rw [← Φ.orderedRefills_length hAdm]; change rs.length = 0; rw [h]; rfl
      exact hk.ne_empty (Finset.card_eq_zero.mp h0)
    let htype := Φ.satisfiesHierarchyTyping hAdm
    let C_iso := shiftedCycleIso A hnd hne htype
    -- (1) Strict nesting, uniqueness, linear independence, k ≤ d
    (rs.length = k ∧
      (∀ (i j : ℕ) (hi : i < rs.length) (hj : j < rs.length),
        i < j → A.detectionSupport rs[j] ⊂ A.detectionSupport rs[i]) ∧
      (∀ (i : ℕ) (hi : i < rs.length), (A.detectionSupport rs[i]).Nonempty) ∧
      (∀ rs' : List (Nonzero V), rs'.length = k → (∀ x, x ∈ rs' ↔ x ∈ Φ.flippedRefills) →
        (∀ (i j : ℕ) (hi : i < rs'.length) (hj : j < rs'.length),
          i < j → A.detectionSupport rs'[j] ⊂ A.detectionSupport rs'[i]) → rs' = rs) ∧
      LinearIndependent K (fun i : Fin rs.length => (rs[i.val]).val) ∧
      k ≤ Module.finrank K V) ∧
    -- (2) Disjoint (k + 1)-type partition, forced refills, and nonemptiness of positive types
    ((∀ d ∈ A.dirs,
        (IsType0Dir rs d ∧ ¬ Φ.isFlipped d) ∨
        ∃ (j : ℕ) (hj : j < rs.length),
          IsTypePosDir rs j hj d ∧ Φ.isFlipped d ∧ A.refill d = rs[j]) ∧
      (∀ (j : ℕ) (hj : j < rs.length), ∃ d ∈ A.dirs, IsTypePosDir rs j hj d)) ∧
    -- (3) Containment, sharp bound n ≤ n_k, equality iff D = allowedDirs, monotonicity
    (A.dirs ⊆ allowedDirs K rs ∧
      A.dirs.card ≤ nBound (Module.finrank K V) (Fintype.card K) k ∧
      (A.dirs.card = nBound (Module.finrank K V) (Fintype.card K) k ↔ A.dirs = allowedDirs K rs) ∧
      (∀ m, 1 ≤ m → m ≤ k → A.dirs.card ≤ nBound (Module.finrank K V) (Fintype.card K) m)) ∧
    -- (4) Shifted cycle flips = Φ's flips, suffix cycles exist, unique factorization Φ = Ψ ∘ C
    (C_iso.flippedDirs = Φ.flippedDirs ∧
      C_iso.flippedRefills = Φ.flippedRefills ∧
      (∀ (j : ℕ) (hj : j < rs.length),
        (suffixCycleIso A hnd htype hj).flippedRefills = (rs.drop j).toFinset) ∧
      ∃ Ψ : BlockIso (A.transportByCycle hnd hne htype) B,
        Ψ.IsUnflippedIso ∧
        (∀ x : Nonzero V, Φ.toEquiv x = Ψ.toEquiv (C_iso.toEquiv x)) ∧
        (∀ Ψ' : BlockIso (A.transportByCycle hnd hne htype) B,
          (∀ x : Nonzero V, Φ.toEquiv x = Ψ'.toEquiv (C_iso.toEquiv x)) →
          Ψ'.toEquiv = Ψ.toEquiv)) := by
  intro rs k hnd hne htype C_iso
  have hpos_ne : ∀ (j : ℕ) (hj : j < rs.length), ∃ d ∈ A.dirs, IsTypePosDir rs j hj d := by
    intro j hj
    have hj' : j < (Φ.orderedRefills hAdm).length := hj
    obtain ⟨d, hd, hdt⟩ := Φ.exists_dir_of_dirType hAdm (j := j + 1) (by omega) (by omega)
    have hspec := Φ.dirType_pos_spec hAdm hd (by omega)
    refine ⟨d, hd, ?_, ?_, ?_⟩
    · have hrf : A.refill d = rs[j] := by simpa [hdt] using hspec.2.1
      rw [← hrf]; exact A.refill_admissible d hd
    · intro i hi hij
      have hrf : A.refill d = rs[j] := by simpa [hdt] using hspec.2.1
      rw [← hrf]; exact hspec.2.2.1 ⟨i, hi⟩ (by dsimp; omega)
    · intro i hi hji
      exact hspec.2.2.2 ⟨i, hi⟩ (by dsimp; omega)
  have htyping2 : ∀ d ∈ A.dirs,
      (IsType0Dir rs d ∧ ¬ Φ.isFlipped d) ∨
      ∃ (j : ℕ) (hj : j < rs.length),
        IsTypePosDir rs j hj d ∧ Φ.isFlipped d ∧ A.refill d = rs[j] := by
    intro d hd
    by_cases ht0 : Φ.dirType hAdm d = 0
    · left
      refine ⟨?_, Φ.not_isFlipped_of_dirType_eq_zero hAdm hd ht0⟩
      intro r hr
      rcases List.getElem_of_mem hr with ⟨i, hi, rfl⟩
      refine Classical.byContradiction fun hne0 => ?_
      have := (Φ.dirType_eval_ne_zero_iff hAdm hd ⟨i, hi⟩).mp hne0
      omega
    · right
      have ht_pos : 0 < Φ.dirType hAdm d := Nat.pos_of_ne_zero ht0
      have hle_k : Φ.dirType hAdm d ≤ rs.length := Φ.dirType_le hAdm d
      have hspec := Φ.dirType_pos_spec hAdm hd ht_pos
      refine ⟨Φ.dirType hAdm d - 1, by omega, ⟨?_, ?_, ?_⟩, hspec.1, hspec.2.1⟩
      · rw [← hspec.2.1]; exact A.refill_admissible d hd
      · intro i hi hij; rw [← hspec.2.1]; exact hspec.2.2.1 ⟨i, hi⟩ (by dsimp; omega)
      · intro i hi hji; exact hspec.2.2.2 ⟨i, hi⟩ (by dsimp; omega)
  refine ⟨⟨Φ.orderedRefills_length hAdm,
      fun i j hi hj hij => Φ.orderedRefills_ssubset hAdm hi hj hij,
      fun i hi => Φ.orderedRefills_detectionSupport_nonempty hAdm hi,
      fun rs' hl hm hn => Φ.orderedRefills_unique hAdm rs' hl hm hn,
      Φ.orderedRefills_linearIndependent hAdm,
      Φ.card_flippedRefills_le_dim hAdm⟩,
    ⟨htyping2, hpos_ne⟩,
    ⟨Φ.dirs_subset_allowedDirs hAdm,
      Φ.card_dirs_le_nBound hAdm,
      Φ.card_dirs_eq_nBound_iff hAdm,
      fun m hm1 hmk => Φ.card_dirs_le_nBound_of_le hAdm hm1 hmk⟩,
    ⟨?_, ?_, fun j hj => suffixCycleIso_flippedRefills A hAdm hnd htype hj hpos_ne,
      Φ.factor_shiftedCycle hAdm hk⟩⟩
  · -- C_iso.flippedDirs = Φ.flippedDirs
    rw [shiftedCycleIso_flippedDirs A hAdm hnd hne htype]
    ext d
    simp only [BlockIso.flippedDirs, Finset.mem_filter]
    constructor
    · rintro ⟨hd, hnot0⟩
      rcases htyping2 d hd with ⟨h0, _⟩ | ⟨_, _, _, hfl, _⟩
      · exact absurd h0 hnot0
      · exact ⟨hd, hfl⟩
    · rintro ⟨hd, hfl⟩
      rcases htyping2 d hd with ⟨_, hnf⟩ | ⟨j, hj, hp, _, _⟩
      · exact absurd hfl hnf
      · exact ⟨hd, fun h0 => not_isTypePosDir_of_isType0Dir h0 hj hp⟩
  · -- C_iso.flippedRefills = Φ.flippedRefills
    rw [shiftedCycleIso_flippedRefills A hAdm hnd hne htype hpos_ne]
    ext r
    simp only [List.mem_toFinset]
    exact Φ.mem_orderedRefills_iff hAdm r

end ConsolidatedTheorem34

end AffineRigidity
