import AffineRigidity.FlipHierarchyComplete
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic

set_option linter.unusedSectionVars false

/-!
# Section 4 Foundations — Unflipped Structure (`Affine_Rigidity_v2_1.pdf`)

Formalizes Phase 2A–2D of the Section 4 unflipped structure theory:
* **2A. Unflipped Partition Preservation**: Starting strictly from an abstract unordered
  `BlockIso` satisfying `IsUnflippedIso` in the admissible regime (never assuming partition
  preservation), proves that `Φ.extendZero : Equiv.Perm V` maps each complete source
  hyperplane partition `Π_d` onto the recovered target partition `Π'_{ρ(d)}`, yielding
  zero-fixing level bijections `u_d : Equiv.Perm K` with `(ρ d).rep (ψ x) = u_d (d.rep x)`.
* **2B. Radical Quotient**: Defines the common radical `R₀ = ⋂_{d ∈ D} ker d`, proves
  preservation of the same-fiber equivalence relation `ψ x - ψ y ∈ R₀' ↔ x - y ∈ R₀` in
  both directions, constructs the induced quotient bijection `V ⧸ R₀ ≃ V ⧸ R₀'`, and
  proves the dimension and cardinality identities `finrank (V ⧸ R₀) = finrank (V ⧸ R₀')`,
  `finrank R₀ = finrank R₀'`, and `card R₀ = q^(d - r)`.
* **2C. Two-Coordinate Additivity**: For the general functional equation
  `b₁ * g₁ x + b₂ * g₂ y = u (a₁ * x + a₂ * y)` with nonzero `a₁, a₂, b₁, b₂` and
  `g₁ 0 = g₂ 0 = u 0 = 0`, proves additivity of `u`, `g₁`, and `g₂` and the exact general
  relation `g₂ t = (b₁ / b₂) * g₁ ((a₂ / a₁) * t)` (simplifying to `(b₁ / b₂) * g₁ t`
  only under the explicit adapted-coordinate hypothesis `a₁ = a₂`).
* **2D. Multiplicativity Subfield `K(g)`**: For an additive bijection `g : K ≃+ K` fixing `1`,
  proves `K(g) = {c | ∀ x, g (c * x) = g c * g x}` is a subfield of `K`, and for every
  subfield `E ≤ K(g)` of a finite field `K`, proves `g` restricts to a field automorphism
  `σ : E ≃+* E` and `g` is `σ`-semilinear over `E` (`g ∈ ΓL_E(K)`).
-/

namespace AffineRigidity

open scoped Classical

section UnflippedPartition

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V] [DecidableEq V]

/-- Complete hyperplane equivalence relation for direction `d`: `x` and `y` lie on the same
    level of `d` iff `d.rep x = d.rep y` (representative-invariant). -/
def sameLevel (d : Direction K V) (x y : V) : Prop :=
  d.rep x = d.rep y

/-- Representative invariance of `sameLevel`. -/
lemma sameLevel_iff_of_mk {d : Direction K V} {f : Module.Dual K V} (hf : f ≠ 0)
    (hmk : Projectivization.mk K f hf = d) (x y : V) :
    sameLevel d x y ↔ f x = f y :=
  (Direction.apply_eq_iff hf hmk x y).symm

/-- For an unflipped `BlockIso`, removing the unique refill point from `P_d` shows that
    `Φ` maps `puncturedKer d` onto `puncturedKer (ρ d)`. -/
lemma BlockIso.mapBlock_puncturedKer_of_unflipped {A B : Presentation K V}
    (Φ : BlockIso A B) (hAdm : Admissible K V) (hunf : Φ.IsUnflippedIso)
    {d : Direction K V} (hd : d ∈ A.dirs) :
    Φ.mapBlock (puncturedKer d) = puncturedKer (Φ.dirMap hAdm d) := by
  have hnotfl : ¬ Φ.isFlipped d := by
    intro hfl
    have hmem : d ∈ Φ.flippedDirs := Finset.mem_filter.mpr ⟨hd, hfl⟩
    rw [hunf] at hmem
    exact Finset.not_mem_empty d hmem
  have hpad : Φ.mapBlock (A.padded d) = B.padded (Φ.dirMap hAdm d) :=
    (Φ.isUnflipped_iff hAdm hd).mp ((Φ.not_isFlipped_iff_isUnflipped hAdm hd).mp hnotfl)
  have href : Φ.toEquiv (A.refill d) = B.refill (Φ.dirMap hAdm d) :=
    Φ.dirMap_refill hAdm hd
  have hnotA : A.refill d ∉ puncturedKer d := by
    simp [puncturedKer, A.refill_admissible d hd]
  have hnotB : B.refill (Φ.dirMap hAdm d) ∉ puncturedKer (Φ.dirMap hAdm d) := by
    simp [puncturedKer, B.refill_admissible _ (Φ.dirMap_mem hAdm hd)]
  have hkerA : puncturedKer d = (A.padded d).erase (A.refill d) := by
    simp [Presentation.padded, paddedBlock, Finset.erase_insert hnotA]
  have hkerB : puncturedKer (Φ.dirMap hAdm d) =
      (B.padded (Φ.dirMap hAdm d)).erase (B.refill (Φ.dirMap hAdm d)) := by
    simp [Presentation.padded, paddedBlock, Finset.erase_insert hnotB]
  rw [hkerA, hkerB, ← hpad, ← href]
  ext y
  simp only [BlockIso.mapBlock, Finset.mem_map, Finset.mem_erase, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x, ⟨hne, hx⟩, rfl⟩
    exact ⟨fun h => hne (Φ.toEquiv.injective h), ⟨x, hx, rfl⟩⟩
  · rintro ⟨hne, x, hx, rfl⟩
    exact ⟨x, ⟨fun h => hne (congrArg Φ.toEquiv h), hx⟩, rfl⟩

/-- Under `Φ.extendZero`, `ker d` maps onto `ker (ρ d)` for every `d ∈ A.dirs`. -/
lemma BlockIso.extendZero_mem_ker_iff {A B : Presentation K V}
    (Φ : BlockIso A B) (hAdm : Admissible K V) (hunf : Φ.IsUnflippedIso)
    {d : Direction K V} (hd : d ∈ A.dirs) (x : V) :
    (Φ.dirMap hAdm d).rep (Φ.extendZero x) = 0 ↔ d.rep x = 0 := by
  by_cases hx0 : x = 0
  · subst hx0
    simp [BlockIso.extendZero]
  · have hmem_iff : Φ.toEquiv ⟨x, hx0⟩ ∈ Φ.mapBlock (puncturedKer d) ↔
        ⟨x, hx0⟩ ∈ puncturedKer d := by
      simp [BlockIso.mapBlock]
    rw [Φ.mapBlock_puncturedKer_of_unflipped hAdm hunf hd] at hmem_iff
    have hext : Φ.extendZero x = (Φ.toEquiv ⟨x, hx0⟩).val := by
      simp [BlockIso.extendZero, hx0]
    rw [hext]
    simpa [puncturedKer] using hmem_iff

/-- For every `d ∈ A.dirs` and every nonzero level `a : Kˣ`, an unflipped `BlockIso` maps
    `intactBlock d a` onto `intactBlock (ρ d) b` for a unique `b : Kˣ`. -/
lemma BlockIso.exists_target_level_of_unflipped {A B : Presentation K V}
    (Φ : BlockIso A B) (hAdm : Admissible K V) (hunf : Φ.IsUnflippedIso)
    {d : Direction K V} (hd : d ∈ A.dirs) (a : Kˣ) :
    ∃ b : Kˣ, Φ.mapBlock (intactBlock d a) = intactBlock (Φ.dirMap hAdm d) b := by
  have hnotfl : ¬ Φ.isFlipped d := by
    intro hfl
    have hmem : d ∈ Φ.flippedDirs := Finset.mem_filter.mpr ⟨hd, hfl⟩
    rw [hunf] at hmem
    exact Finset.not_mem_empty d hmem
  by_cases ha : a = A.refillUnit d hd
  · subst ha
    exact ⟨B.refillUnit (Φ.dirMap hAdm d) (Φ.dirMap_mem hAdm hd),
      Φ.mapBlock_endpointIntact_of_not_isFlipped hAdm hd hnotfl⟩
  · obtain ⟨b, _, hmap⟩ := Φ.mapBlock_center hAdm hd ha
    exact ⟨b, hmap⟩

/-- **Phase 2A (Unflipped Complete Partition Preservation)**:
    For any abstract `BlockIso` satisfying `IsUnflippedIso` in the admissible regime,
    for each `d ∈ A.dirs` there exists a unique zero-fixing level bijection `u : Equiv.Perm K`
    (`u 0 = 0`) such that:
    1. `(ρ d).rep (Φ.extendZero x) = u (d.rep x)` for all `x : V`;
    2. `(levelV d a).map Φ.extendZero.toEmbedding = levelV (ρ d) (u a)` for all `a : K`;
    3. `sameLevel (ρ d) (Φ.extendZero x) (Φ.extendZero y) ↔ sameLevel d x y` for all `x, y : V`. -/
theorem BlockIso.unflipped_preserves_partition {A B : Presentation K V}
    (Φ : BlockIso A B) (hAdm : Admissible K V) (hunf : Φ.IsUnflippedIso)
    {d : Direction K V} (hd : d ∈ A.dirs) :
    ∃ u : Equiv.Perm K,
      u 0 = 0 ∧
      (∀ x : V, (Φ.dirMap hAdm d).rep (Φ.extendZero x) = u (d.rep x)) ∧
      (∀ a : K, (levelV d a).map Φ.extendZero.toEmbedding = levelV (Φ.dirMap hAdm d) (u a)) := by
  -- Define uFun : K → K sending 0 ↦ 0 and (a : Kˣ) ↦ chosen b from exists_target_level_of_unflipped
  let uFun : K → K := fun c =>
    if hc : c = 0 then 0
    else (Classical.choose (Φ.exists_target_level_of_unflipped hAdm hunf hd (Units.mk0 c hc))).val
  have hu0 : uFun 0 = 0 := by simp [uFun]
  have hu_eval : ∀ x : V, (Φ.dirMap hAdm d).rep (Φ.extendZero x) = uFun (d.rep x) := by
    intro x
    by_cases hdx : d.rep x = 0
    · rw [hdx, hu0]
      exact (Φ.extendZero_mem_ker_iff hAdm hunf hd x).mpr hdx
    · have hx0 : x ≠ 0 := fun h => hdx (by rw [h, map_zero])
      have hext : Φ.extendZero x = (Φ.toEquiv ⟨x, hx0⟩).val := by simp [BlockIso.extendZero, hx0]
      let a : Kˣ := Units.mk0 (d.rep x) hdx
      have hspec := Classical.choose_spec (Φ.exists_target_level_of_unflipped hAdm hunf hd a)
      have hx_in : (⟨x, hx0⟩ : Nonzero V) ∈ intactBlock d a := by simp [intactBlock, a]
      have hfx_in : Φ.toEquiv ⟨x, hx0⟩ ∈ intactBlock (Φ.dirMap hAdm d)
          (Classical.choose (Φ.exists_target_level_of_unflipped hAdm hunf hd a)) := by
        rw [← hspec]
        exact Finset.mem_map.mpr ⟨⟨x, hx0⟩, hx_in, rfl⟩
      simp only [intactBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hfx_in
      rw [hext, hfx_in]
      simp [uFun, hdx, a]
  -- uFun is surjective (since (ρ d).rep and Φ.extendZero are surjective), hence bijective on finite K
  have hu_surj : Function.Surjective uFun := by
    intro c
    obtain ⟨y, hy⟩ := (Φ.dirMap hAdm d).rep_surjective c
    refine ⟨d.rep (Φ.extendZero.symm y), ?_⟩
    rw [← hu_eval (Φ.extendZero.symm y), Equiv.apply_symm_apply, hy]
  have hu_bij : Function.Bijective uFun :=
    (Finite.injective_iff_surjective.mpr hu_surj) |> fun hinj => ⟨hinj, hu_surj⟩
  let u : Equiv.Perm K := Equiv.ofBijective uFun hu_bij
  refine ⟨u, hu0, hu_eval, ?_⟩
  intro a
  ext y
  simp only [levelV, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hu_eval x, hx]
    rfl
  · intro hy
    refine ⟨Φ.extendZero.symm y, ?_, Equiv.apply_symm_apply _ y⟩
    have h1 := hu_eval (Φ.extendZero.symm y)
    rw [Equiv.apply_symm_apply, hy] at h1
    exact u.injective h1.symm

/-- Same-level equivalence preservation in both directions for an unflipped `BlockIso`. -/
theorem BlockIso.unflipped_preserves_sameLevel {A B : Presentation K V}
    (Φ : BlockIso A B) (hAdm : Admissible K V) (hunf : Φ.IsUnflippedIso)
    {d : Direction K V} (hd : d ∈ A.dirs) (x y : V) :
    sameLevel (Φ.dirMap hAdm d) (Φ.extendZero x) (Φ.extendZero y) ↔ sameLevel d x y := by
  obtain ⟨u, _, heval, _⟩ := Φ.unflipped_preserves_partition hAdm hunf hd
  unfold sameLevel
  rw [heval x, heval y]
  exact u.injective.eq_iff

end UnflippedPartition

section RadicalQuotient

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V] [DecidableEq V]

/-- The common radical `R₀ = D^⊥ = ⋂_{d ∈ D} ker d ⊆ V` of a finite direction set `D`. -/
noncomputable def radical (dirs : Finset (Direction K V)) : Submodule K V :=
  ⨅ d ∈ dirs, d.ker

lemma mem_radical_iff {dirs : Finset (Direction K V)} {x : V} :
    x ∈ radical dirs ↔ ∀ d ∈ dirs, d.rep x = 0 := by
  simp only [radical, Submodule.mem_iInf, Direction.ker, LinearMap.mem_ker]

lemma sub_mem_radical_iff {dirs : Finset (Direction K V)} {x y : V} :
    x - y ∈ radical dirs ↔ ∀ d ∈ dirs, d.rep x = d.rep y := by
  simp only [mem_radical_iff, map_sub, sub_eq_zero]

/-- **Phase 2B (Radical Fiber Equivalence Preservation in Both Directions)**:
    For an unflipped `BlockIso Φ : A → B`, `Φ.extendZero` preserves the `R₀`-coset relation
    `x - y ∈ R₀` in both directions:
    `Φ.extendZero x - Φ.extendZero y ∈ radical B.dirs ↔ x - y ∈ radical A.dirs`. -/
theorem BlockIso.unflipped_preserves_radical_coset {A B : Presentation K V}
    (Φ : BlockIso A B) (hAdm : Admissible K V) (hunf : Φ.IsUnflippedIso) (x y : V) :
    Φ.extendZero x - Φ.extendZero y ∈ radical B.dirs ↔ x - y ∈ radical A.dirs := by
  rw [sub_mem_radical_iff, sub_mem_radical_iff]
  constructor
  · intro hB d hd
    have h1 := hB (Φ.dirMap hAdm d) (Φ.dirMap_mem hAdm hd)
    exact (Φ.unflipped_preserves_sameLevel hAdm hunf hd x y).mp h1
  · intro hA d' hd'
    obtain ⟨d, hd, rfl⟩ := Φ.dirMap_surjOn hAdm hd'
    exact (Φ.unflipped_preserves_sameLevel hAdm hunf hd x y).mpr (hA d hd)

/-- Zero-fiber preservation: `Φ.extendZero x ∈ radical B.dirs ↔ x ∈ radical A.dirs`. -/
theorem BlockIso.unflipped_mem_radical_iff {A B : Presentation K V}
    (Φ : BlockIso A B) (hAdm : Admissible K V) (hunf : Φ.IsUnflippedIso) (x : V) :
    Φ.extendZero x ∈ radical B.dirs ↔ x ∈ radical A.dirs := by
  have h := Φ.unflipped_preserves_radical_coset hAdm hunf x 0
  have h0 : Φ.extendZero 0 = 0 := by simp [BlockIso.extendZero]
  simpa [h0] using h

/-- **Phase 2B (Induced Quotient Bijection `V ⧸ R₀ ≃ V ⧸ R₀'`)**:
    Every unflipped `BlockIso Φ : A → B` induces a canonical bijection on the radical quotients
    `V ⧸ radical A.dirs ≃ V ⧸ radical B.dirs` fixing `0` and commuting with `Submodule.Quotient.mk`. -/
noncomputable def BlockIso.radicalQuotientEquiv {A B : Presentation K V}
    (Φ : BlockIso A B) (hAdm : Admissible K V) (hunf : Φ.IsUnflippedIso) :
    (V ⧸ radical A.dirs) ≃ (V ⧸ radical B.dirs) where
  toFun q := Quotient.liftOn' q
    (fun x : V => Submodule.Quotient.mk (p := radical B.dirs) (Φ.extendZero x))
    (fun x y hxy => by
      apply (Submodule.Quotient.eq (radical B.dirs)).mpr
      have hmk : Submodule.Quotient.mk (p := radical A.dirs) x = Submodule.Quotient.mk y :=
        Quotient.sound' hxy
      have hrel : x - y ∈ radical A.dirs := (Submodule.Quotient.eq (radical A.dirs)).mp hmk
      exact (Φ.unflipped_preserves_radical_coset hAdm hunf x y).mpr hrel)
  invFun q := Quotient.liftOn' q
    (fun y : V => Submodule.Quotient.mk (p := radical A.dirs) (Φ.extendZero.symm y))
    (fun y₁ y₂ hy => by
      apply (Submodule.Quotient.eq (radical A.dirs)).mpr
      have hmk : Submodule.Quotient.mk (p := radical B.dirs) y₁ = Submodule.Quotient.mk y₂ :=
        Quotient.sound' hy
      have hrel : y₁ - y₂ ∈ radical B.dirs := (Submodule.Quotient.eq (radical B.dirs)).mp hmk
      have h := Φ.unflipped_preserves_radical_coset hAdm hunf (Φ.extendZero.symm y₁) (Φ.extendZero.symm y₂)
      simp only [Equiv.apply_symm_apply] at h
      exact h.mp hrel)
  left_inv q := by
    refine Quotient.inductionOn' q fun x => ?_
    change Submodule.Quotient.mk (p := radical A.dirs) (Φ.extendZero.symm (Φ.extendZero x)) =
      Submodule.Quotient.mk (p := radical A.dirs) x
    rw [Equiv.symm_apply_apply]
  right_inv q := by
    refine Quotient.inductionOn' q fun y => ?_
    change Submodule.Quotient.mk (p := radical B.dirs) (Φ.extendZero (Φ.extendZero.symm y)) =
      Submodule.Quotient.mk (p := radical B.dirs) y
    rw [Equiv.apply_symm_apply]

lemma BlockIso.radicalQuotientEquiv_mk {A B : Presentation K V}
    (Φ : BlockIso A B) (hAdm : Admissible K V) (hunf : Φ.IsUnflippedIso) (x : V) :
    Φ.radicalQuotientEquiv hAdm hunf (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (Φ.extendZero x) := rfl

lemma BlockIso.radicalQuotientEquiv_zero {A B : Presentation K V}
    (Φ : BlockIso A B) (hAdm : Admissible K V) (hunf : Φ.IsUnflippedIso) :
    Φ.radicalQuotientEquiv hAdm hunf 0 = 0 := by
  change Φ.radicalQuotientEquiv hAdm hunf (Submodule.Quotient.mk 0) = Submodule.Quotient.mk 0
  rw [BlockIso.radicalQuotientEquiv_mk]
  have h0 : Φ.extendZero 0 = 0 := by simp [BlockIso.extendZero]
  rw [h0]

/-- **Phase 2B (Dimension and Cardinality Identities for Radical Quotient)**:
    1. `finrank K (V ⧸ radical A.dirs) = finrank K (V ⧸ radical B.dirs)`,
    2. `finrank K (radical A.dirs) = finrank K (radical B.dirs)`,
    3. `finrank K (radical A.dirs) = d - finrank K (V ⧸ radical A.dirs)`,
    4. `Fintype.card (radical A.dirs) = q ^ (d - finrank K (V ⧸ radical A.dirs))`,
    5. `Fintype.card (radical A.dirs) = Fintype.card (radical B.dirs)`. -/
theorem BlockIso.radical_dim_card_identities {A B : Presentation K V}
    (Φ : BlockIso A B) (hAdm : Admissible K V) (hunf : Φ.IsUnflippedIso) :
    Module.finrank K (V ⧸ radical A.dirs) = Module.finrank K (V ⧸ radical B.dirs) ∧
    Module.finrank K (radical A.dirs) = Module.finrank K (radical B.dirs) ∧
    Module.finrank K (radical A.dirs) = Module.finrank K V - Module.finrank K (V ⧸ radical A.dirs) ∧
    Fintype.card (radical A.dirs) =
      (Fintype.card K) ^ (Module.finrank K V - Module.finrank K (V ⧸ radical A.dirs)) ∧
    Fintype.card (radical A.dirs) = Fintype.card (radical B.dirs) := by
  haveI : Fintype (V ⧸ radical A.dirs) := Fintype.ofFinite _
  haveI : Fintype (V ⧸ radical B.dirs) := Fintype.ofFinite _
  have hcard_q : Fintype.card (V ⧸ radical A.dirs) = Fintype.card (V ⧸ radical B.dirs) :=
    Fintype.card_congr (Φ.radicalQuotientEquiv hAdm hunf)
  rw [Module.card_eq_pow_finrank (K := K) (V := V ⧸ radical A.dirs),
    Module.card_eq_pow_finrank (K := K) (V := V ⧸ radical B.dirs)] at hcard_q
  have hq1 : 1 < Fintype.card K := Fintype.one_lt_card
  have hdim_q : Module.finrank K (V ⧸ radical A.dirs) = Module.finrank K (V ⧸ radical B.dirs) :=
    Nat.pow_right_injective hq1 hcard_q
  have haddA := Submodule.finrank_quotient_add_finrank (radical A.dirs)
  have haddB := Submodule.finrank_quotient_add_finrank (radical B.dirs)
  have hdim_r : Module.finrank K (radical A.dirs) = Module.finrank K (radical B.dirs) := by omega
  have hdim_sub : Module.finrank K (radical A.dirs) =
      Module.finrank K V - Module.finrank K (V ⧸ radical A.dirs) := by omega
  have hcard_rA : Fintype.card (radical A.dirs) =
      (Fintype.card K) ^ (Module.finrank K V - Module.finrank K (V ⧸ radical A.dirs)) := by
    rw [Module.card_eq_pow_finrank (K := K) (V := radical A.dirs), hdim_sub]
  have hcard_rB : Fintype.card (radical A.dirs) = Fintype.card (radical B.dirs) := by
    rw [Module.card_eq_pow_finrank (K := K) (V := radical A.dirs),
      Module.card_eq_pow_finrank (K := K) (V := radical B.dirs), hdim_r]
  exact ⟨hdim_q, hdim_r, hdim_sub, hcard_rA, hcard_rB⟩

end RadicalQuotient

section TwoCoordinateAdditivity

variable {K : Type*} [Field K]

/-- **Phase 2C (Two-Coordinate Additivity — General Relation)**:
    Suppose `b₁ * g₁ x + b₂ * g₂ y = u (a₁ * x + a₂ * y)` for all `x, y : K`,
    where `a₁, a₂, b₁, b₂ ≠ 0` and `g₁ 0 = 0`, `g₂ 0 = 0`, `u 0 = 0`.
    Then:
    1. `u`, `g₁`, and `g₂` are all additive (`f (x + y) = f x + f y`);
    2. `b₁ * g₁ x = u (a₁ * x)` and `b₂ * g₂ y = u (a₂ * y)` for all `x, y`;
    3. Exact general proportionality relation:
       `g₂ t = (b₁ / b₂) * g₁ ((a₂ / a₁) * t)` for all `t : K`
       (never silently assuming `a₁ = a₂`). -/
theorem two_coord_additivity
    {a₁ a₂ b₁ b₂ : K} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    {g₁ g₂ u : K → K} (hg₁0 : g₁ 0 = 0) (hg₂0 : g₂ 0 = 0)
    (heq : ∀ x y : K, b₁ * g₁ x + b₂ * g₂ y = u (a₁ * x + a₂ * y)) :
    (∀ s t : K, u (s + t) = u s + u t) ∧
    (∀ x y : K, g₁ (x + y) = g₁ x + g₁ y) ∧
    (∀ x y : K, g₂ (x + y) = g₂ x + g₂ y) ∧
    (∀ x : K, b₁ * g₁ x = u (a₁ * x)) ∧
    (∀ y : K, b₂ * g₂ y = u (a₂ * y)) ∧
    (∀ t : K, g₂ t = (b₁ / b₂) * g₁ ((a₂ / a₁) * t)) := by
  have hu1 : ∀ x : K, b₁ * g₁ x = u (a₁ * x) := by
    intro x
    have h := heq x 0
    simpa [hg₂0] using h
  have hu2 : ∀ y : K, b₂ * g₂ y = u (a₂ * y) := by
    intro y
    have h := heq 0 y
    simpa [hg₁0] using h
  have hu_add : ∀ s t : K, u (s + t) = u s + u t := by
    intro s t
    have h := heq (a₁⁻¹ * s) (a₂⁻¹ * t)
    rw [hu1 (a₁⁻¹ * s), hu2 (a₂⁻¹ * t)] at h
    have h1 : a₁ * (a₁⁻¹ * s) = s := by rw [← mul_assoc, mul_inv_cancel₀ ha₁, one_mul]
    have h2 : a₂ * (a₂⁻¹ * t) = t := by rw [← mul_assoc, mul_inv_cancel₀ ha₂, one_mul]
    rw [h1, h2] at h
    exact h.symm
  have hg₁_add : ∀ x y : K, g₁ (x + y) = g₁ x + g₁ y := by
    intro x y
    apply mul_left_cancel₀ hb₁
    rw [mul_add, hu1, hu1, hu1, mul_add, hu_add]
  have hg₂_add : ∀ x y : K, g₂ (x + y) = g₂ x + g₂ y := by
    intro x y
    apply mul_left_cancel₀ hb₂
    rw [mul_add, hu2, hu2, hu2, mul_add, hu_add]
  have hrel : ∀ t : K, g₂ t = (b₁ / b₂) * g₁ ((a₂ / a₁) * t) := by
    intro t
    have h1 : b₂ * g₂ t = b₁ * g₁ ((a₂ / a₁) * t) := by
      rw [hu2 t, hu1 ((a₂ / a₁) * t)]
      congr 1
      field_simp [ha₁]
    calc g₂ t = b₂⁻¹ * (b₂ * g₂ t) := by rw [← mul_assoc, inv_mul_cancel₀ hb₂, one_mul]
      _ = b₂⁻¹ * (b₁ * g₁ ((a₂ / a₁) * t)) := by rw [h1]
      _ = (b₁ / b₂) * g₁ ((a₂ / a₁) * t) := by rw [div_eq_mul_inv]; ring
  exact ⟨hu_add, hg₁_add, hg₂_add, hu1, hu2, hrel⟩

/-- **Phase 2C (Adapted-Coordinate Specialization)**:
    When adapted coordinates equalize the source coefficients (`a₁ = a₂`), the general
    relation simplifies to `g₂ t = (b₁ / b₂) * g₁ t`. -/
theorem two_coord_rel_of_adapted
    {a₁ a₂ b₁ b₂ : K} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hadapt : a₁ = a₂)
    {g₁ g₂ u : K → K} (hg₁0 : g₁ 0 = 0) (hg₂0 : g₂ 0 = 0)
    (heq : ∀ x y : K, b₁ * g₁ x + b₂ * g₂ y = u (a₁ * x + a₂ * y)) :
    ∀ t : K, g₂ t = (b₁ / b₂) * g₁ t := by
  have hrel := (two_coord_additivity ha₁ ha₂ hb₁ hb₂ hg₁0 hg₂0 heq).2.2.2.2.2
  intro t
  have h := hrel t
  rw [← hadapt, div_self ha₁, one_mul] at h
  exact h

end TwoCoordinateAdditivity

section MultiplicativitySubfield

variable {K : Type*} [Field K]

/-- **Phase 2D (Multiplicativity Subfield `K(g)`)**:
    For an additive bijection `g : K ≃+ K` fixing `1`,
    `K(g) = {c ∈ K | ∀ x ∈ K, g (c * x) = g c * g x}` is a subfield of `K`. -/
def multSubfield (g : K ≃+ K) (hg1 : g 1 = 1) : Subfield K where
  carrier := {c : K | ∀ x : K, g (c * x) = g c * g x}
  zero_mem' x := by simp
  one_mem' x := by simp [hg1]
  add_mem' {c d} hc hd x := by
    rw [add_mul, map_add, map_add, hc x, hd x, add_mul]
  neg_mem' {c} hc x := by
    rw [neg_mul, map_neg, map_neg, hc x, neg_mul]
  mul_mem' {c d} hc hd x := by
    have hcd : g (c * d) = g c * g d := hc d
    rw [mul_assoc, hc (d * x), hd x, hcd, mul_assoc]
  inv_mem' {c} hc x := by
    by_cases hc0 : c = 0
    · subst hc0; simp
    · have hgc0 : g c ≠ 0 := fun h => hc0 (g.injective (h.trans (map_zero g).symm))
      have hinv : ∀ y : K, g (c⁻¹ * y) = (g c)⁻¹ * g y := by
        intro y
        apply mul_left_cancel₀ hgc0
        rw [← hc (c⁻¹ * y), ← mul_assoc, mul_inv_cancel₀ hc0, one_mul,
          ← mul_assoc, mul_inv_cancel₀ hgc0, one_mul]
      have hgcinv : g c⁻¹ = (g c)⁻¹ := by
        have h1 := hinv 1
        simpa [hg1] using h1
      rw [hinv x, hgcinv]

lemma mem_multSubfield_iff (g : K ≃+ K) (hg1 : g 1 = 1) (c : K) :
    c ∈ multSubfield g hg1 ↔ ∀ x : K, g (c * x) = g c * g x := Iff.rfl

/-- Over a finite field `K`, any subfield `E` equals the exact root set `{x ∈ K | x ^ |E| = x}`. -/
lemma mem_subfield_iff_pow_card_eq [Fintype K] (E : Subfield K) [Fintype E] (x : K) :
    x ∈ E ↔ x ^ (Fintype.card E) = x := by
  set n := Fintype.card E
  have hn2 : 2 ≤ n := by
    have h1 : 1 < Fintype.card E := Fintype.one_lt_card
    omega
  constructor
  · intro hx
    have hE : (⟨x, hx⟩ : E) ^ n = ⟨x, hx⟩ := FiniteField.pow_card (⟨x, hx⟩ : E)
    exact congrArg Subtype.val hE
  · intro hpow
    -- Consider P = X^n - X ∈ K[X]; its roots contain all n elements of E, and |roots| ≤ deg P = n
    let P : Polynomial K := Polynomial.X ^ n - Polynomial.X
    have hdeg_Xn : (Polynomial.X ^ n : Polynomial K).natDegree = n := Polynomial.natDegree_X_pow n
    have hdeg_X : (Polynomial.X : Polynomial K).natDegree = 1 := Polynomial.natDegree_X
    have hdeg_lt : (Polynomial.X : Polynomial K).natDegree < (Polynomial.X ^ n : Polynomial K).natDegree := by
      rw [hdeg_Xn, hdeg_X]; omega
    have hdeg_P : P.natDegree = n := by
      have := Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg_lt
      simpa [P, hdeg_Xn] using this
    have hP_ne : P ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdeg_P
      omega
    -- Every element of E is a root of P
    let Eset : Finset K := (Finset.univ : Finset E).map (Function.Embedding.subtype (fun a : K => a ∈ E))
    have hEset_card : Eset.card = n := by simp [Eset, n]
    have hEset_sub : Eset ⊆ P.roots.toFinset := by
      intro a ha
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      rcases Finset.mem_map.mp ha with ⟨e, _, rfl⟩
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero,
        Function.Embedding.coe_subtype]
      exact congrArg Subtype.val (FiniteField.pow_card e)
    have hroots_le : P.roots.toFinset.card ≤ n := by
      calc P.roots.toFinset.card
          ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ = n := hdeg_P
    have hroots_eq : Eset = P.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hEset_sub (by omega)
    have hx_root : x ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp [P, n, hpow]
    rw [← hroots_eq] at hx_root
    rcases Finset.mem_map.mp hx_root with ⟨e, _, rfl⟩
    exact e.property

/-- **Phase 2D (Field-Automorphism Restriction & `ΓL_E(K)` Semilinearity)**:
    For a finite field `K`, an additive bijection `g : K ≃+ K` fixing `1`, and ANY subfield
    `E ≤ multSubfield g hg1`:
    1. `g` maps `E` into `E` (`∀ c ∈ E, g c ∈ E`), inducing a field automorphism `σ : E ≃+* E`
       with `(σ c : K) = g c` for all `c : E`;
    2. `g` is `σ`-semilinear over `E`: `g ((c : K) * x) = (σ c : K) * g x` for all `c : E, x : K`. -/
theorem multSubfield_restrict_aut [Fintype K] (g : K ≃+ K) (hg1 : g 1 = 1)
    (E : Subfield K) (hE : E ≤ multSubfield g hg1) :
    ∃ σ : E ≃+* E,
      (∀ c : E, (σ c : K) = g c.val) ∧
      (∀ (c : E) (x : K), g (c.val * x) = (σ c : K) * g x) := by
  haveI : Fintype E := Fintype.ofFinite E
  -- Step 1: g preserves powers on E, hence g(c) ∈ E for all c ∈ E
  have hmul_E : ∀ c : E, ∀ x : K, g (c.val * x) = g c.val * g x :=
    fun c x => hE c.property x
  have hpow_E : ∀ (c : E) (m : ℕ), g (c.val ^ m) = (g c.val) ^ m := by
    intro c m
    induction m with
    | zero => simpa using hg1
    | succ k ih =>
      rw [pow_succ', pow_succ', hmul_E c (c.val ^ k), ih]
  have hmem_E : ∀ c : E, g c.val ∈ E := by
    intro c
    rw [mem_subfield_iff_pow_card_eq E (g c.val)]
    rw [← hpow_E c (Fintype.card E)]
    have hc_pow : c.val ^ (Fintype.card E) = c.val :=
      (mem_subfield_iff_pow_card_eq E c.val).mp c.property
    rw [hc_pow]
  -- Step 2: Build injective ring hom E →+* E, upgrade to E ≃+* E by finiteness
  let φ : E →+* E :=
    { toFun := fun c => ⟨g c.val, hmem_E c⟩
      map_one' := Subtype.ext hg1
      map_mul' := fun c d => Subtype.ext (hmul_E c d.val)
      map_zero' := Subtype.ext (map_zero g)
      map_add' := fun c d => Subtype.ext (map_add g c.val d.val) }
  have hφ_inj : Function.Injective φ := by
    intro c₁ c₂ h
    exact Subtype.ext (g.injective (congrArg Subtype.val h))
  have hφ_bij : Function.Bijective φ :=
    ⟨hφ_inj, Finite.injective_iff_surjective.mp hφ_inj⟩
  let σ : E ≃+* E := RingEquiv.ofBijective φ hφ_bij
  refine ⟨σ, fun c => rfl, fun c x => hmul_E c x⟩

end MultiplicativitySubfield

end AffineRigidity
