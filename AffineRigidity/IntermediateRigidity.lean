import AffineRigidity.MainRigidity

set_option linter.unusedSectionVars false

/-!
# Theorem 5.1(2) — Intermediate-Density Classification (`B(d, q) < n ≤ n_2(d, q)`)

Formally establishes Theorem 5.1(2) of `Affine_Rigidity_v2_1.pdf` across the complete
admissible parameter range `(q ≥ 3 ∧ d ≥ 3) ∨ (q = 2 ∧ d ≥ 4)`:

1. **Exact Trichotomy (`intermediate_density_classification`)**:
   Whenever `A.dirs.card > B(d, q)` (in particular for all `B(d, q) < n ≤ n_2(d, q)`),
   every abstract unordered `Φ : BlockIso A B` has `|Φ.flippedRefills| ≤ 2` (since
   `n_3(d, q) ≤ B(d, q) < n`), and satisfies a pairwise mutually exclusive, unique trichotomy:
   * **Class 0**: `Φ = L` for a unique `L ∈ ΓL(V)`;
   * **Class 1**: `Φ = L ∘ S_p` for unique `(L, p)` with `IsConcentratedAt A p`;
   * **Class 2**: `Φ = L ∘ C_{r₁, r₂}` for unique `(L, r₁, r₂)` with linearly independent
     `r₁, r₂ ∈ X` (`r₁ ≠ r₂`) and `SatisfiesHierarchyTyping A [r₁, r₂]`.
   Uniqueness and mutual exclusion explicitly cover `(q, d) = (2, 4)` since `k + ℓ ≤ 4 ≤ 6`.

2. **Universal Realizability of All Three Classes (`intermediate_density_all_three_classes_nonempty`)**:
   For every admissible `(K, V)` and every integer `n` satisfying `B(d, q) < n ≤ n_2(d, q)`,
   all three isomorphism classes (`L`, `L ∘ S_p`, and `L ∘ C_{r₁, r₂}`) are nonempty at
   exact retained direction count `|D_A| = n`.

3. **Sharpness of Concentration-Point Uniqueness (`concentration_point_unique_sharp`)**:
   At the exact boundary `|D_A| = n_2(d, q)` (`D = (q - 1) q^(d - 2)`), there exists a valid
   presentation `A` with two distinct linearly independent concentration points `p₁ ≠ p₂`
   (`IsConcentratedAt A p₁ ∧ IsConcentratedAt A p₂`).
-/

namespace AffineRigidity

open scoped Classical

section IntermediateDefs

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V] [DecidableEq V]

/-- `Φ : BlockIso A B` is represented by `L ∘ C_{r₁, r₂}` (`L ∈ ΓL(V)` and a 2-refill
    shifted 3-cycle `C_{r₁, r₂}`). -/
def IsSemilinearTwoCycleMap {A B : Presentation K V} (Φ : BlockIso A B)
    (L : SemilinearAuto K V) (r₁ r₂ : Nonzero V) : Prop :=
  ∀ x : Nonzero V, (Φ.toEquiv x).val = L.toEquiv (shiftedCycleV [r₁, r₂] x.val)

end IntermediateDefs

private lemma exists_nonzero_not_ker_local {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (d : Direction K V) : ∃ x : Nonzero V, d.rep x.val ≠ 0 := by
  have hne : d.rep ≠ 0 := d.rep_nonzero
  obtain ⟨v, hv⟩ : ∃ v : V, d.rep v ≠ 0 :=
    Classical.byContradiction fun hall => by
      push_neg at hall
      exact hne (LinearMap.ext hall)
  have hv0 : v ≠ 0 := fun h => hv (by rw [h, map_zero])
  exact ⟨⟨v, hv0⟩, hv⟩

private lemma linearIndependent_pair_of_list2 {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V]
    {rs : List (Nonzero V)} {r₁ r₂ : Nonzero V} (hrs : rs = [r₁, r₂])
    (hli : LinearIndependent K (fun i : Fin rs.length => (rs[i.val]).val)) :
    LinearIndependent K ![r₁.val, r₂.val] := by
  subst hrs
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc i
  exact hli c (by simpa [Fin.sum_univ_two] using hc) i

section IntermediateClassification

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V] [DecidableEq V]

/-- Whenever `A.dirs.card > B(d, q)`, at most 2 distinct flipped refills can occur
    (because `n_3(d, q) ≤ N_{d-1}(q) ≤ B(d, q) < A.dirs.card`). -/
theorem card_flippedRefills_le_two_of_gt_threshold (hAdm : Admissible K V)
    {A B : Presentation K V} (Φ : BlockIso A B)
    (hgt : unflippedThreshold (Module.finrank K V) (Fintype.card K) < A.dirs.card) :
    Φ.flippedRefills.card ≤ 2 := by
  have hchain := regime_separation_chain hAdm
  have hn3 : nBound (Module.finrank K V) (Fintype.card K) 3 < A.dirs.card :=
    lt_of_le_of_lt (hchain.1.trans hchain.2.1) hgt
  by_contra hge
  have hge3 : 3 ≤ Φ.flippedRefills.card := by omega
  have hle := Φ.card_dirs_le_nBound_of_le hAdm (k := 3) (by omega) hge3
  omega

/-- Zero-flip case for `A.dirs.card > B(d, q)`: `Φ = L ∈ ΓL(V)`. -/
theorem zero_flip_semilinear_of_gt_threshold (hAdm : Admissible K V)
    {A B : Presentation K V} (Φ : BlockIso A B)
    (hgt : unflippedThreshold (Module.finrank K V) (Fintype.card K) < A.dirs.card)
    (hk0 : Φ.flippedRefills.card = 0) :
    Φ.IsUnflippedIso ∧ ∃ L : SemilinearAuto K V, IsSemilinearMap Φ L := by
  have hunf : Φ.IsUnflippedIso := by
    show Φ.flippedDirs = ∅
    rw [Finset.eq_empty_iff_forall_not_mem]
    intro d hd
    have hmem : A.refill d ∈ Φ.flippedRefills := Finset.mem_image.mpr ⟨d, hd, rfl⟩
    have hpos : 0 < Φ.flippedRefills.card := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  exact ⟨hunf, unflipped_blockIso_semilinear_of_gt_threshold hAdm Φ hunf hgt⟩

/-- One-flip case for `A.dirs.card > B(d, q)`: `Φ = L ∘ S_p` with `IsConcentratedAt A p`. -/
theorem one_flip_semilinear_swap_of_gt_threshold (hAdm : Admissible K V)
    {A B : Presentation K V} (Φ : BlockIso A B)
    (hgt : unflippedThreshold (Module.finrank K V) (Fintype.card K) < A.dirs.card)
    (hk1 : Φ.flippedRefills.card = 1) :
    ∃ (L : SemilinearAuto K V) (p : Nonzero V),
      IsConcentratedAt A p ∧ IsSemilinearSwapMap Φ L p := by
  let rs := Φ.orderedRefills hAdm
  have hlen : rs.length = 1 := by rw [BlockIso.orderedRefills_length, hk1]
  have hne : rs ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  obtain ⟨p, hp_eq⟩ : ∃ p : Nonzero V, rs = [p] := by
    cases h : rs with
    | nil => exact absurd h hne
    | cons a tl =>
      rw [h] at hlen
      cases tl with
      | nil => exact ⟨a, rfl⟩
      | cons _ _ => simp at hlen
  have hlen' : (Φ.orderedRefills hAdm).length = 1 := hlen
  have hconc : IsConcentratedAt A p := by
    intro d hd hne0
    have htype_pos : 0 < Φ.dirType hAdm d := by
      have hiff := Φ.dirType_eval_ne_zero_iff hAdm hd (i := ⟨0, by omega⟩)
      have h0 : (Φ.orderedRefills hAdm)[0]'(by omega) = p := by
        simp only [show Φ.orderedRefills hAdm = [p] from hp_eq]; rfl
      exact hiff.mp (by rw [h0]; exact hne0)
    have hspec := Φ.dirType_pos_spec hAdm hd htype_pos
    have hle1 : Φ.dirType hAdm d ≤ 1 := by have := Φ.dirType_le hAdm d; omega
    have hteq1 : Φ.dirType hAdm d = 1 := by omega
    have hrf := hspec.2.1
    have hidx : (Φ.orderedRefills hAdm)[Φ.dirType hAdm d - 1]'(by omega) = p := by
      simp only [hteq1, show Φ.orderedRefills hAdm = [p] from hp_eq]; rfl
    exact hrf.trans hidx
  obtain ⟨Ψ, hunf, hcomp, _⟩ := Φ.factor_shiftedCycle hAdm (Finset.card_pos.mp (by omega))
  obtain ⟨L, hL⟩ := unflipped_blockIso_semilinear_of_gt_threshold hAdm Ψ hunf hgt
  refine ⟨L, p, hconc, fun x => ?_⟩
  rw [hcomp x, hL]
  congr 1
  change shiftedCycleV rs x.val = exceptionalSwapV p x.val
  rw [hp_eq]
  rfl

/-- Two-flip case for `A.dirs.card > B(d, q)`: `Φ = L ∘ C_{r₁, r₂}` with linearly independent
    `r₁, r₂ : Nonzero V` (`r₁ ≠ r₂`) and `SatisfiesHierarchyTyping A [r₁, r₂]`. -/
theorem two_flip_semilinear_twoCycle_of_gt_threshold (hAdm : Admissible K V)
    {A B : Presentation K V} (Φ : BlockIso A B)
    (hgt : unflippedThreshold (Module.finrank K V) (Fintype.card K) < A.dirs.card)
    (hk2 : Φ.flippedRefills.card = 2) :
    ∃ (L : SemilinearAuto K V) (r₁ r₂ : Nonzero V),
      r₁ ≠ r₂ ∧
      LinearIndependent K ![r₁.val, r₂.val] ∧
      SatisfiesHierarchyTyping A [r₁, r₂] ∧
      IsSemilinearTwoCycleMap Φ L r₁ r₂ := by
  let rs := Φ.orderedRefills hAdm
  have hlen : rs.length = 2 := by rw [BlockIso.orderedRefills_length, hk2]
  obtain ⟨r₁, r₂, hrs_eq⟩ : ∃ r₁ r₂ : Nonzero V, rs = [r₁, r₂] := by
    cases h : rs with
    | nil => rw [h] at hlen; simp at hlen
    | cons a tl =>
      rw [h] at hlen
      cases tl with
      | nil => simp at hlen
      | cons b tl2 =>
        cases tl2 with
        | nil => exact ⟨a, b, rfl⟩
        | cons _ _ => simp at hlen
  have hnd : ([r₁, r₂] : List (Nonzero V)).Nodup := by
    rw [← hrs_eq]; exact Φ.orderedRefills_nodup hAdm
  have hne12 : r₁ ≠ r₂ := by
    simpa [List.nodup_cons] using hnd
  have hli_rs := Φ.orderedRefills_linearIndependent hAdm
  have hli12 : LinearIndependent K ![r₁.val, r₂.val] :=
    linearIndependent_pair_of_list2 hrs_eq hli_rs
  have htyping : SatisfiesHierarchyTyping A [r₁, r₂] := by
    rw [← hrs_eq]
    exact Φ.satisfiesHierarchyTyping hAdm
  obtain ⟨Ψ, hunf, hcomp, _⟩ := Φ.factor_shiftedCycle hAdm (Finset.card_pos.mp (by omega))
  obtain ⟨L, hL⟩ := unflipped_blockIso_semilinear_of_gt_threshold hAdm Ψ hunf hgt
  refine ⟨L, r₁, r₂, hne12, hli12, htyping, fun x => ?_⟩
  rw [hcomp x, hL]
  congr 1
  change shiftedCycleV rs x.val = shiftedCycleV [r₁, r₂] x.val
  rw [hrs_eq]

/-- Mutual exclusion between `L` and `L' ∘ C_{r₁, r₂}` (`r₁ ≠ r₂`). -/
theorem semilinear_and_twoCycle_mutually_exclusive (hAdm : Admissible K V)
    {A B : Presentation K V} {Φ : BlockIso A B}
    {L₁ L₂ : SemilinearAuto K V} {r₁ r₂ : Nonzero V} (hne : r₁ ≠ r₂)
    (h1 : IsSemilinearMap Φ L₁) (h2 : IsSemilinearTwoCycleMap Φ L₂ r₁ r₂) :
    False := by
  have hd3 : 3 ≤ Module.finrank K V := by rcases hAdm with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hnd : ([r₁, r₂] : List (Nonzero V)).Nodup := by simp [hne]
  have hbound : 2 * (([] : List (Nonzero V)).length + ([r₁, r₂] : List (Nonzero V)).length + 1) <
      Fintype.card V :=
    admissible_uniqueness_bound hAdm (by simp) (by simp; omega) (by simp)
  have heq : ∀ x : Nonzero V,
      L₁.toEquiv (shiftedCycleV ([] : List (Nonzero V)) x.val) =
      L₂.toEquiv (shiftedCycleV [r₁, r₂] x.val) := fun x => (h1 x).symm.trans (h2 x)
  have hres := uniqueness_semilinear_shiftedCycle L₁ L₂ List.nodup_nil hnd hbound heq
  exact List.noConfusion hres.1

/-- Mutual exclusion between `L ∘ S_p` and `L' ∘ C_{r₁, r₂}` (`r₁ ≠ r₂`). -/
theorem swap_and_twoCycle_mutually_exclusive (hAdm : Admissible K V)
    {A B : Presentation K V} {Φ : BlockIso A B}
    {L₁ L₂ : SemilinearAuto K V} {p r₁ r₂ : Nonzero V} (hne : r₁ ≠ r₂)
    (h1 : IsSemilinearSwapMap Φ L₁ p) (h2 : IsSemilinearTwoCycleMap Φ L₂ r₁ r₂) :
    False := by
  have hd3 : 3 ≤ Module.finrank K V := by rcases hAdm with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hnd : ([r₁, r₂] : List (Nonzero V)).Nodup := by simp [hne]
  have hbound : 2 * (([p] : List (Nonzero V)).length + ([r₁, r₂] : List (Nonzero V)).length + 1) <
      Fintype.card V :=
    admissible_uniqueness_bound hAdm (by simp; omega) (by simp; omega) (by simp)
  have heq : ∀ x : Nonzero V,
      L₁.toEquiv (shiftedCycleV [p] x.val) =
      L₂.toEquiv (shiftedCycleV [r₁, r₂] x.val) := fun x => (h1 x).symm.trans (h2 x)
  have hres := uniqueness_semilinear_shiftedCycle L₁ L₂ (List.nodup_singleton p) hnd hbound heq
  have hlen := congrArg List.length hres.1
  simp at hlen

/-- Uniqueness of `(L, r₁, r₂)` in `Φ = L ∘ C_{r₁, r₂}` (explicitly covering `q = 2, d = 4`). -/
theorem semilinear_twoCycle_unique (hAdm : Admissible K V)
    {A B : Presentation K V} {Φ : BlockIso A B}
    {L₁ L₂ : SemilinearAuto K V} {r₁ r₂ s₁ s₂ : Nonzero V}
    (hner : r₁ ≠ r₂) (hnes : s₁ ≠ s₂)
    (h1 : IsSemilinearTwoCycleMap Φ L₁ r₁ r₂) (h2 : IsSemilinearTwoCycleMap Φ L₂ s₁ s₂) :
    r₁ = s₁ ∧ r₂ = s₂ ∧ L₁.toEquiv = L₂.toEquiv ∧ L₁.aut = L₂.aut := by
  have hd3 : 3 ≤ Module.finrank K V := by rcases hAdm with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hndr : ([r₁, r₂] : List (Nonzero V)).Nodup := by simp [hner]
  have hnds : ([s₁, s₂] : List (Nonzero V)).Nodup := by simp [hnes]
  have hbound : 2 * (([r₁, r₂] : List (Nonzero V)).length + ([s₁, s₂] : List (Nonzero V)).length + 1) <
      Fintype.card V :=
    admissible_uniqueness_bound hAdm (by simp; omega) (by simp; omega) (by simp)
  have heq : ∀ x : Nonzero V,
      L₁.toEquiv (shiftedCycleV [r₁, r₂] x.val) =
      L₂.toEquiv (shiftedCycleV [s₁, s₂] x.val) := fun x => (h1 x).symm.trans (h2 x)
  have hres := uniqueness_semilinear_shiftedCycle L₁ L₂ hndr hnds hbound heq
  have h12 := List.cons.inj hres.1
  have h22 := List.cons.inj h12.2
  exact ⟨h12.1, h22.1, AddEquiv.ext hres.2.1, hres.2.2⟩

/-- **THEOREM 5.1(2) — INTERMEDIATE-DENSITY CLASSIFICATION**
    (`Affine_Rigidity_v2_1.pdf`, Section 5, Theorem 5.1(2)).

    Starting exclusively from `Admissible K V`, two valid presentations `A, B`, an abstract
    unordered `Φ : BlockIso A B`, and `A.dirs.card > B(d, q)` (covering the entire
    intermediate-density regime `B(d, q) < n ≤ n_2(d, q)` as well as `n > n_2(d, q)`),
    proves unconditionally:
    1. **Exact Pairwise Mutually Exclusive Trichotomy**: `Φ` belongs to exactly one of:
       - Class 0: `Φ = L` (`L ∈ ΓL(V)`),
       - Class 1: `Φ = L ∘ S_p` with `IsConcentratedAt A p`,
       - Class 2: `Φ = L ∘ C_{r₁, r₂}` with `r₁ ≠ r₂`, `LinearIndependent K ![r₁.val, r₂.val]`,
         and `SatisfiesHierarchyTyping A [r₁, r₂]`.
    2. **Complete Uniqueness**: `(L)`, `(L, p)`, and `(L, r₁, r₂)` are uniquely determined in
       their respective classes across the full admissible regime (including `q = 2, d = 4`). -/
theorem intermediate_density_classification (hAdm : Admissible K V)
    {A B : Presentation K V} (Φ : BlockIso A B)
    (hgt : unflippedThreshold (Module.finrank K V) (Fintype.card K) < A.dirs.card) :
    -- (1) Exact mutually exclusive trichotomy
    (((∃ L : SemilinearAuto K V, IsSemilinearMap Φ L) ∧
        (¬ ∃ (L : SemilinearAuto K V) (p : Nonzero V), IsSemilinearSwapMap Φ L p) ∧
        (¬ ∃ (L : SemilinearAuto K V) (r₁ r₂ : Nonzero V), r₁ ≠ r₂ ∧ IsSemilinearTwoCycleMap Φ L r₁ r₂)) ∨
     ((∃ (L : SemilinearAuto K V) (p : Nonzero V),
        IsSemilinearSwapMap Φ L p ∧ IsConcentratedAt A p) ∧
        (¬ ∃ L : SemilinearAuto K V, IsSemilinearMap Φ L) ∧
        (¬ ∃ (L : SemilinearAuto K V) (r₁ r₂ : Nonzero V), r₁ ≠ r₂ ∧ IsSemilinearTwoCycleMap Φ L r₁ r₂)) ∨
     ((∃ (L : SemilinearAuto K V) (r₁ r₂ : Nonzero V),
        r₁ ≠ r₂ ∧ LinearIndependent K ![r₁.val, r₂.val] ∧
        SatisfiesHierarchyTyping A [r₁, r₂] ∧ IsSemilinearTwoCycleMap Φ L r₁ r₂) ∧
        (¬ ∃ L : SemilinearAuto K V, IsSemilinearMap Φ L) ∧
        (¬ ∃ (L : SemilinearAuto K V) (p : Nonzero V), IsSemilinearSwapMap Φ L p))) ∧
    -- (2) Complete uniqueness in all three classes
    (∀ L₁ L₂ : SemilinearAuto K V,
      IsSemilinearMap Φ L₁ → IsSemilinearMap Φ L₂ →
      L₁.toEquiv = L₂.toEquiv ∧ L₁.aut = L₂.aut) ∧
    (∀ (L₁ L₂ : SemilinearAuto K V) (p₁ p₂ : Nonzero V),
      IsSemilinearSwapMap Φ L₁ p₁ → IsSemilinearSwapMap Φ L₂ p₂ →
      p₁ = p₂ ∧ L₁.toEquiv = L₂.toEquiv ∧ L₁.aut = L₂.aut) ∧
    (∀ (L₁ L₂ : SemilinearAuto K V) (r₁ r₂ s₁ s₂ : Nonzero V),
      r₁ ≠ r₂ → s₁ ≠ s₂ →
      IsSemilinearTwoCycleMap Φ L₁ r₁ r₂ → IsSemilinearTwoCycleMap Φ L₂ s₁ s₂ →
      r₁ = s₁ ∧ r₂ = s₂ ∧ L₁.toEquiv = L₂.toEquiv ∧ L₁.aut = L₂.aut) := by
  refine ⟨?_, fun _ _ h1 h2 => semilinear_unique hAdm h1 h2,
    fun _ _ _ _ h1 h2 => semilinear_swap_unique hAdm h1 h2,
    fun _ _ _ _ _ _ hnr hns h1 h2 => semilinear_twoCycle_unique hAdm hnr hns h1 h2⟩
  have hle2 := card_flippedRefills_le_two_of_gt_threshold hAdm Φ hgt
  by_cases hk0 : Φ.flippedRefills.card = 0
  · left
    obtain ⟨_, L, hL⟩ := zero_flip_semilinear_of_gt_threshold hAdm Φ hgt hk0
    refine ⟨⟨L, hL⟩, ?_, ?_⟩
    · rintro ⟨L', p, hs⟩; exact semilinear_and_swap_mutually_exclusive hAdm hL hs
    · rintro ⟨L', r₁, r₂, hne, h2⟩; exact semilinear_and_twoCycle_mutually_exclusive hAdm hne hL h2
  · by_cases hk1 : Φ.flippedRefills.card = 1
    · right; left
      obtain ⟨L, p, hconc, hs⟩ := one_flip_semilinear_swap_of_gt_threshold hAdm Φ hgt hk1
      refine ⟨⟨L, p, hs, hconc⟩, ?_, ?_⟩
      · rintro ⟨L', hL'⟩; exact semilinear_and_swap_mutually_exclusive hAdm hL' hs
      · rintro ⟨L', r₁, r₂, hne, h2⟩; exact swap_and_twoCycle_mutually_exclusive hAdm hne hs h2
    · right; right
      have hk2 : Φ.flippedRefills.card = 2 := by omega
      obtain ⟨L, r₁, r₂, hne, hli, htyp, h2⟩ :=
        two_flip_semilinear_twoCycle_of_gt_threshold hAdm Φ hgt hk2
      refine ⟨⟨L, r₁, r₂, hne, hli, htyp, h2⟩, ?_, ?_⟩
      · rintro ⟨L', hL'⟩; exact semilinear_and_twoCycle_mutually_exclusive hAdm hne hL' h2
      · rintro ⟨L', p, hs⟩; exact swap_and_twoCycle_mutually_exclusive hAdm hne hs h2

end IntermediateClassification

section IntermediateRealizabilityAndSharpness

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V] [DecidableEq V]

/-- Helper: identity `BlockIso A A`. -/
private def blockIsoRefl (A : Presentation K V) : BlockIso A A where
  toEquiv := Equiv.refl (Nonzero V)
  map_blocks := by
    ext B
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨B', hB', rfl⟩
      convert hB'
      ext x; simp
    · intro hB
      refine ⟨B, hB, ?_⟩
      ext x; simp

/-- **THEOREM 5.1(2) — UNIVERSAL NONEMPTINESS OF ALL THREE CLASSES AT EVERY `n ∈ (B(d, q), n_2(d, q)]`**:
    For every admissible `(K, V)` and every integer `n` with `B(d, q) < n ≤ n_2(d, q)`,
    there exist concrete `n`-direction presentations and abstract block-family isomorphisms
    realizing each of the three mutually exclusive classes (`L`, `L ∘ S_p`, and `L ∘ C_{r₁, r₂}`). -/
theorem intermediate_density_all_three_classes_nonempty (hAdm : Admissible K V)
    {n : ℕ}
    (hgt : unflippedThreshold (Module.finrank K V) (Fintype.card K) < n)
    (hle : n ≤ nBound (Module.finrank K V) (Fintype.card K) 2) :
    -- Class 0 nonempty at exact direction count n
    (∃ (A B : Presentation K V) (Φ : BlockIso A B) (L : SemilinearAuto K V),
      A.dirs.card = n ∧ IsSemilinearMap Φ L) ∧
    -- Class 1 nonempty at exact direction count n (genuinely not Class 0)
    (∃ (A B : Presentation K V) (Φ : BlockIso A B) (L : SemilinearAuto K V) (p : Nonzero V),
      A.dirs.card = n ∧ IsConcentratedAt A p ∧ IsSemilinearSwapMap Φ L p ∧
      ¬ ∃ L' : SemilinearAuto K V, IsSemilinearMap Φ L') ∧
    -- Class 2 nonempty at exact direction count n (genuinely neither Class 0 nor Class 1)
    (∃ (A B : Presentation K V) (Φ : BlockIso A B) (L : SemilinearAuto K V) (r₁ r₂ : Nonzero V),
      A.dirs.card = n ∧ r₁ ≠ r₂ ∧ LinearIndependent K ![r₁.val, r₂.val] ∧
      IsSemilinearTwoCycleMap Φ L r₁ r₂ ∧
      (¬ ∃ L' : SemilinearAuto K V, IsSemilinearMap Φ L') ∧
      (¬ ∃ (L' : SemilinearAuto K V) (p : Nonzero V), IsSemilinearSwapMap Φ L' p)) := by
  letI : Fintype (Direction K V) := fintypeDirection
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hd3 : 3 ≤ Module.finrank K V := by rcases hAdm with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hB_ge2 : 2 ≤ unflippedThreshold (Module.finrank K V) (Fintype.card K) := by
    have h1 := Nproj_pred_le_unflippedThreshold hq hd3
    have h2 : Nproj (Fintype.card K) 2 ≤ Nproj (Fintype.card K) (Module.finrank K V - 1) :=
      Nproj_mono hq (by omega)
    have h3 : Nproj (Fintype.card K) 2 = Fintype.card K + 1 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Nproj_succ_eq hq, Nproj_one hq, pow_one]
    omega
  have hn_pos : 1 ≤ n := by omega
  have hcard_univ : (Finset.univ : Finset (Direction K V)).card =
      Nproj (Fintype.card K) (Module.finrank K V) := by
    have htop := card_directions_in_submodule (⊤ : Submodule K (Module.Dual K V))
    rw [finrank_top, Subspace.dual_finrank_eq] at htop
    simpa using htop
  have hn_le_univ : n ≤ (Finset.univ : Finset (Direction K V)).card := by
    rw [hcard_univ, Nproj_dim_eq_nBound_two_add hq (by omega)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · -- Class 0: any n-subset of all directions with identity BlockIso
    obtain ⟨dirs0, _, hcard0⟩ := Finset.exists_subset_card_eq hn_le_univ
    have hne0 : dirs0.Nonempty := Finset.card_pos.mp (by omega)
    let A0 : Presentation K V :=
      { dirs := dirs0
        dirs_nonempty := hne0
        refill := fun d => Classical.choose (exists_nonzero_not_ker_local d)
        refill_admissible := fun d _ => Classical.choose_spec (exists_nonzero_not_ker_local d) }
    exact ⟨A0, A0, blockIsoRefl A0, SemilinearAuto.id K V, hcard0, fun _ => rfl⟩
  · -- Class 1: n-subset of allowedDirs [p] with constant refill p on Type 1 ⇒ L ∘ S_p with L = id
    have h1d : 1 ≤ Module.finrank K V := by omega
    let rs1 := stdIndepTuple K V h1d
    have hlen1 : rs1.length = 1 := stdIndepTuple_length h1d
    have hne1 : rs1 ≠ [] := by intro h; rw [h] at hlen1; simp at hlen1
    have hli1 := stdIndepTuple_linearIndependent (K := K) (V := V) h1d
    obtain ⟨p, hp_eq⟩ : ∃ p : Nonzero V, rs1 = [p] := by
      cases h : rs1 with
      | nil => exact absurd h hne1
      | cons a tl =>
        rw [h] at hlen1
        cases tl with
        | nil => exact ⟨a, rfl⟩
        | cons _ _ => simp at hlen1
    let Aext := extremalPresentation hne1 hli1
    have hcard_ext : Aext.dirs.card = Nproj (Fintype.card K) (Module.finrank K V) := by
      change (allowedDirs K rs1).card = Nproj (Fintype.card K) (Module.finrank K V)
      rw [card_allowedDirs hli1, hlen1]
      unfold nBound
      have hsucc := Nproj_succ_eq hq (Module.finrank K V - 1)
      rw [show Module.finrank K V - 1 + 1 = Module.finrank K V by omega] at hsucc
      omega
    have hn_le_ext1 : n ≤ Aext.dirs.card := by
      rw [hcard_ext, Nproj_dim_eq_nBound_two_add hq (by omega)]; omega
    obtain ⟨dirs1, hsub1, hcard1⟩ := Finset.exists_subset_card_eq hn_le_ext1
    have hne_dirs1 : dirs1.Nonempty := Finset.card_pos.mp (by omega)
    let A1 : Presentation K V :=
      { dirs := dirs1
        dirs_nonempty := hne_dirs1
        refill := Aext.refill
        refill_admissible := fun d hd => Aext.refill_admissible d (hsub1 hd) }
    have htyp1 : SatisfiesHierarchyTyping A1 [p] := by
      intro d hd
      rw [← hp_eq]
      exact extremalPresentation_satisfiesTyping hne1 hli1 d (hsub1 hd)
    have hconc1 : IsConcentratedAt A1 p := by
      intro d hd hne0
      rcases htyp1 d hd with h0 | ⟨j, hj, hrf, _, _⟩
      · exact absurd (h0 p (List.mem_singleton_self p)) hne0
      · have hj0 : j = 0 := by simp at hj; omega
        subst hj0; simpa using hrf
    let Φ1 := transportedSwapIso hconc1
    have hsw1 : IsSemilinearSwapMap Φ1 (SemilinearAuto.id K V) p := fun _ => rfl
    exact ⟨A1, _, Φ1, SemilinearAuto.id K V, p, hcard1, hconc1, hsw1,
      fun ⟨L', hL'⟩ => semilinear_and_swap_mutually_exclusive hAdm hL' hsw1⟩
  · -- Class 2: n-subset of allowedDirs [r₁, r₂] (size n_2 ≥ n) ⇒ id ∘ C_{r₁, r₂}
    have h2d : 2 ≤ Module.finrank K V := by omega
    let rs2 := stdIndepTuple K V h2d
    have hlen2 : rs2.length = 2 := stdIndepTuple_length h2d
    have hne2 : rs2 ≠ [] := by intro h; rw [h] at hlen2; simp at hlen2
    have hnd2 : rs2.Nodup := stdIndepTuple_nodup h2d
    have hli2 := stdIndepTuple_linearIndependent (K := K) (V := V) h2d
    obtain ⟨r₁, r₂, hrs2_eq⟩ : ∃ r₁ r₂ : Nonzero V, rs2 = [r₁, r₂] := by
      cases h : rs2 with
      | nil => exact absurd h hne2
      | cons a tl =>
        rw [h] at hlen2
        cases tl with
        | nil => simp at hlen2
        | cons b tl2 =>
          cases tl2 with
          | nil => exact ⟨a, b, rfl⟩
          | cons _ _ => simp at hlen2
    have hne12 : r₁ ≠ r₂ := by
      rw [hrs2_eq] at hnd2
      simpa [List.nodup_cons] using hnd2
    have hli12 : LinearIndependent K ![r₁.val, r₂.val] :=
      linearIndependent_pair_of_list2 hrs2_eq hli2
    let Aext := extremalPresentation hne2 hli2
    have hcard_ext : Aext.dirs.card = nBound (Module.finrank K V) (Fintype.card K) 2 := by
      change (allowedDirs K rs2).card = nBound (Module.finrank K V) (Fintype.card K) 2
      rw [card_allowedDirs hli2, hlen2]
    have hn_le_ext2 : n ≤ Aext.dirs.card := by omega
    obtain ⟨dirs2, hsub2, hcard2⟩ := Finset.exists_subset_card_eq hn_le_ext2
    have hne_dirs2 : dirs2.Nonempty := Finset.card_pos.mp (by omega)
    let A2 : Presentation K V :=
      { dirs := dirs2
        dirs_nonempty := hne_dirs2
        refill := Aext.refill
        refill_admissible := fun d hd => Aext.refill_admissible d (hsub2 hd) }
    have htyp2 : SatisfiesHierarchyTyping A2 rs2 := fun d hd =>
      extremalPresentation_satisfiesTyping hne2 hli2 d (hsub2 hd)
    let Φ2 := shiftedCycleIso A2 hnd2 hne2 htyp2
    have h2c : IsSemilinearTwoCycleMap Φ2 (SemilinearAuto.id K V) r₁ r₂ := fun x => by
      change shiftedCycleV rs2 x.val = shiftedCycleV [r₁, r₂] x.val
      rw [hrs2_eq]
    exact ⟨A2, _, Φ2, SemilinearAuto.id K V, r₁, r₂, hcard2, hne12, hli12, h2c,
      fun ⟨L', hL'⟩ => semilinear_and_twoCycle_mutually_exclusive hAdm hne12 hL' h2c,
      fun ⟨L', p', hs'⟩ => swap_and_twoCycle_mutually_exclusive hAdm hne12 hs' h2c⟩

/-- **Sharpness of Concentration-Point Uniqueness at `D = (q - 1) q^(d - 2)` (`|D_A| = n_2(d, q)`)**:
    For every admissible `(K, V)`, there exists a valid presentation `A` with exact direction
    count `A.dirs.card = n_2(d, q)` (`deletionCount A = (q - 1) q^(d - 2)`) that is
    simultaneously concentrated at two distinct linearly independent points `p₁ ≠ p₂`
    (`D_A = p₁⊥ ∪ p₂⊥`). -/
theorem concentration_point_unique_sharp (hAdm : Admissible K V) :
    ∃ (A : Presentation K V) (p₁ p₂ : Nonzero V),
      A.dirs.card = nBound (Module.finrank K V) (Fintype.card K) 2 ∧
      deletionCount A = (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K V - 2) ∧
      p₁ ≠ p₂ ∧
      LinearIndependent K ![p₁.val, p₂.val] ∧
      IsConcentratedAt A p₁ ∧
      IsConcentratedAt A p₂ := by
  letI : Fintype (Direction K V) := fintypeDirection
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hd3 : 3 ≤ Module.finrank K V := by rcases hAdm with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have h2d : 2 ≤ Module.finrank K V := by omega
  let rs := stdIndepTuple K V h2d
  have hlen : rs.length = 2 := stdIndepTuple_length h2d
  have hnd : rs.Nodup := stdIndepTuple_nodup h2d
  have hli_rs := stdIndepTuple_linearIndependent (K := K) (V := V) h2d
  obtain ⟨p₁, p₂, hrs_eq⟩ : ∃ p₁ p₂ : Nonzero V, rs = [p₁, p₂] := by
    cases h : rs with
    | nil => rw [h] at hlen; simp at hlen
    | cons a tl =>
      rw [h] at hlen
      cases tl with
      | nil => simp at hlen
      | cons b tl2 =>
        cases tl2 with
        | nil => exact ⟨a, b, rfl⟩
        | cons _ _ => simp at hlen
  have hne12 : p₁ ≠ p₂ := by rw [hrs_eq] at hnd; simpa [List.nodup_cons] using hnd
  have hli12 : LinearIndependent K ![p₁.val, p₂.val] :=
    linearIndependent_pair_of_list2 hrs_eq hli_rs
  let W₁ : Submodule K (Module.Dual K V) :=
    LinearMap.ker (LinearMap.applyₗ (R := K) (M := V) (M₂ := K) p₁.val)
  let W₂ : Submodule K (Module.Dual K V) :=
    LinearMap.ker (LinearMap.applyₗ (R := K) (M := V) (M₂ := K) p₂.val)
  let S₁ : Finset (Direction K V) := Finset.univ.filter (fun d => d.rep ∈ W₁)
  let S₂ : Finset (Direction K V) := Finset.univ.filter (fun d => d.rep ∈ W₂)
  let dirs := S₁ ∪ S₂
  -- Compute exact finranks of W₁, W₂, W₁ ⊓ W₂ using a basis of V starting with p₁, p₂
  have hfin1 : Module.finrank K W₁ = Module.finrank K V - 1 := by
    let ev : Module.Dual K V →ₗ[K] K := LinearMap.applyₗ p₁.val
    have hsurj : Function.Surjective ev := by
      let W := Submodule.span K (Set.range (fun _ : Unit => p₁.val))
      have hli : LinearIndependent K (fun _ : Unit => p₁.val) :=
        Fintype.linearIndependent_iff.mpr fun c hc () => by
          simp only [Finset.univ_unique, Finset.sum_singleton] at hc
          exact (smul_eq_zero.mp hc).resolve_right p₁.property
      let bW : Basis Unit K W := Basis.span hli
      obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
      let proj : V →ₗ[K] W := Submodule.linearProjOfIsCompl W U hU
      intro c
      refine ⟨(bW.constr K (fun _ => c)).comp proj, ?_⟩
      change (bW.constr K (fun _ => c)) (proj p₁.val) = c
      have hmem : p₁.val ∈ W := Submodule.subset_span ⟨(), rfl⟩
      rw [Submodule.linearProjOfIsCompl_apply_left hU ⟨p₁.val, hmem⟩,
        show (⟨p₁.val, hmem⟩ : W) = bW () from Subtype.ext (Basis.span_apply hli ()).symm,
        Basis.constr_basis]
    have hrr := LinearMap.finrank_range_add_finrank_ker ev
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, Subspace.dual_finrank_eq] at hrr
    change 1 + Module.finrank K W₁ = Module.finrank K V at hrr
    omega
  have hfin2 : Module.finrank K W₂ = Module.finrank K V - 1 := by
    let ev : Module.Dual K V →ₗ[K] K := LinearMap.applyₗ p₂.val
    have hsurj : Function.Surjective ev := by
      let W := Submodule.span K (Set.range (fun _ : Unit => p₂.val))
      have hli : LinearIndependent K (fun _ : Unit => p₂.val) :=
        Fintype.linearIndependent_iff.mpr fun c hc () => by
          simp only [Finset.univ_unique, Finset.sum_singleton] at hc
          exact (smul_eq_zero.mp hc).resolve_right p₂.property
      let bW : Basis Unit K W := Basis.span hli
      obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
      let proj : V →ₗ[K] W := Submodule.linearProjOfIsCompl W U hU
      intro c
      refine ⟨(bW.constr K (fun _ => c)).comp proj, ?_⟩
      change (bW.constr K (fun _ => c)) (proj p₂.val) = c
      have hmem : p₂.val ∈ W := Submodule.subset_span ⟨(), rfl⟩
      rw [Submodule.linearProjOfIsCompl_apply_left hU ⟨p₂.val, hmem⟩,
        show (⟨p₂.val, hmem⟩ : W) = bW () from Subtype.ext (Basis.span_apply hli ()).symm,
        Basis.constr_basis]
    have hrr := LinearMap.finrank_range_add_finrank_ker ev
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, Subspace.dual_finrank_eq] at hrr
    change 1 + Module.finrank K W₂ = Module.finrank K V at hrr
    omega
  have hfin12 : Module.finrank K (↥(W₁ ⊓ W₂)) = Module.finrank K V - 2 := by
    let ev : Module.Dual K V →ₗ[K] (Fin 2 → K) :=
      { toFun := fun f i => f (![p₁.val, p₂.val] i)
        map_add' := fun f g => by ext i; simp
        map_smul' := fun c f => by ext i; simp }
    have hker : LinearMap.ker ev = W₁ ⊓ W₂ := by
      ext f
      simp only [LinearMap.mem_ker, Submodule.mem_inf, W₁, W₂, LinearMap.applyₗ_apply_apply]
      constructor
      · intro hf; exact ⟨congrFun hf 0, congrFun hf 1⟩
      · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption
    have hsurj : Function.Surjective ev := by
      intro y
      let W := Submodule.span K (Set.range ![p₁.val, p₂.val])
      let bW : Basis (Fin 2) K W := Basis.span hli12
      obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
      let proj : V →ₗ[K] W := Submodule.linearProjOfIsCompl W U hU
      refine ⟨(bW.constr K y).comp proj, ?_⟩
      ext i
      change (bW.constr K y) (proj (![p₁.val, p₂.val] i)) = y i
      have hmem : ![p₁.val, p₂.val] i ∈ W := Submodule.subset_span ⟨i, rfl⟩
      rw [Submodule.linearProjOfIsCompl_apply_left hU ⟨![p₁.val, p₂.val] i, hmem⟩,
        show (⟨![p₁.val, p₂.val] i, hmem⟩ : W) = bW i from Subtype.ext (Basis.span_apply hli12 i).symm,
        Basis.constr_basis]
    have hrr := LinearMap.finrank_range_add_finrank_ker ev
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
      Subspace.dual_finrank_eq, hker] at hrr
    change 2 + Module.finrank K (↥(W₁ ⊓ W₂)) = Module.finrank K V at hrr
    omega
  have hcard_dirs : dirs.card = nBound (Module.finrank K V) (Fintype.card K) 2 := by
    have hinter : S₁ ∩ S₂ = Finset.univ.filter (fun d : Direction K V => d.rep ∈ W₁ ⊓ W₂) := by
      ext d; simp [S₁, S₂, Submodule.mem_inf]
    have hcardS1 : S₁.card = Nproj (Fintype.card K) (Module.finrank K V - 1) := by
      rw [card_directions_in_submodule W₁, hfin1]
    have hcardS2 : S₂.card = Nproj (Fintype.card K) (Module.finrank K V - 1) := by
      rw [card_directions_in_submodule W₂, hfin2]
    have hcardS12 : (S₁ ∩ S₂).card = Nproj (Fintype.card K) (Module.finrank K V - 2) := by
      rw [hinter, card_directions_in_submodule (W₁ ⊓ W₂), hfin12]
    have hunion := Finset.card_union_add_card_inter S₁ S₂
    have hn2_eq : 2 * Nproj (Fintype.card K) (Module.finrank K V - 1) =
        nBound (Module.finrank K V) (Fintype.card K) 2 +
          Nproj (Fintype.card K) (Module.finrank K V - 2) := by
      unfold nBound
      rw [show Module.finrank K V - 1 = (Module.finrank K V - 2) + 1 by omega, Nproj_succ_eq hq]
      ring
    change (S₁ ∪ S₂).card = nBound (Module.finrank K V) (Fintype.card K) 2
    omega
  have hne_dirs : dirs.Nonempty := Finset.card_pos.mp (by
    rw [hcard_dirs]; unfold nBound
    have : 1 ≤ Fintype.card K ^ (Module.finrank K V - 2) := Nat.one_le_pow _ _ (by omega)
    omega)
  let A : Presentation K V :=
    { dirs := dirs
      dirs_nonempty := hne_dirs
      refill := fun d =>
        if d.rep p₁.val ≠ 0 then p₁
        else if d.rep p₂.val ≠ 0 then p₂
        else Classical.choose (exists_nonzero_not_ker_local d)
      refill_admissible := fun d _ => by
        by_cases h1 : d.rep p₁.val ≠ 0
        · simp [h1]
        · by_cases h2 : d.rep p₂.val ≠ 0
          · simp [h1, h2]
          · simp only [h1, h2, ↓reduceIte]
            exact Classical.choose_spec (exists_nonzero_not_ker_local d) }
  have hdel : deletionCount A = (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K V - 2) :=
    (deletionCount_eq_iff_card_dirs_eq_nBound_two hAdm A).mpr hcard_dirs
  refine ⟨A, p₁, p₂, hcard_dirs, hdel, hne12, hli12, ?_, ?_⟩
  · intro d _ hne1
    change (if d.rep p₁.val ≠ 0 then p₁ else _) = p₁
    rw [if_pos hne1]
  · intro d hd hne2
    -- Since d ∈ S₁ ∪ S₂ and d.rep p₂.val ≠ 0, we must have d ∈ S₁, i.e., d.rep p₁.val = 0!
    have h10 : d.rep p₁.val = 0 := by
      rcases Finset.mem_union.mp hd with hS1 | hS2
      · exact (Finset.mem_filter.mp hS1).2
      · exact absurd (Finset.mem_filter.mp hS2).2 hne2
    change (if d.rep p₁.val ≠ 0 then p₁ else if d.rep p₂.val ≠ 0 then p₂ else _) = p₂
    rw [if_neg (not_not.mpr h10), if_pos hne2]

end IntermediateRealizabilityAndSharpness

end AffineRigidity
