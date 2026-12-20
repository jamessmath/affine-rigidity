import AffineRigidity.RigidityThreshold
import AffineRigidity.Uniqueness

set_option linter.unusedSectionVars false

/-!
# Phases 3 & 4 — Theorem 5.1(1) (Sharp Generalized Affine Rigidity) and Universal Sharpness

Formally establishes the main high-density rigidity theorem of `Affine_Rigidity_v2_1.pdf`
(Theorem 5.1(1)) and the exact optimality of its threshold `D < (q - 1) * q^(d - 2)` across
the complete admissible parameter range `(q ≥ 3 ∧ d ≥ 3) ∨ (q = 2 ∧ d ≥ 4)`:

## Phase 3 — Theorem 5.1(1) Components A–K
* `deletionCount`: `D = N_d(q) - |D_A|`.
* `IsConcentratedAt`: `∀ d ∈ A.dirs, d.rep p.val ≠ 0 → A.refill d = p`.
* `IsSemilinearMap` / `IsSemilinearSwapMap`: exact representations `L` and `L ∘ S_p`.
* **A** (`deletionCount_lt_iff_card_dirs_gt_nBound_two`): `D < (q - 1) q^(d - 2) ↔ n > n_2(d, q)`.
* **B** (`card_flippedRefills_le_one_of_high_density`): `|Φ.flippedRefills| ≤ 1`.
* **C** (`zero_flip_semilinear_of_high_density`): zero-flip case yields `L ∈ ΓL(V)`.
* **D–F** (`one_flip_semilinear_swap_of_high_density`): 1-flip case yields concentration at `p`,
  shifted-cycle factorization `Φ = Ψ ∘ S_p`, and semilinearity of `Ψ` (`Φ = L ∘ S_p`).
* **G–H** (`semilinear_and_swap_mutually_exclusive`, `semilinear_unique`,
  `semilinear_swap_unique`): uniqueness of `L`, `L.aut`, `p`, and mutual exclusion across the
  full admissible regime (explicitly including `q = 2, d = 4`).
* **I** (`concentration_of_semilinear_swap`): any representation `L ∘ S_p` requires concentration at `p`.
* **J** (`concentration_point_unique_of_high_density`): at most one concentration point `p ∈ X`
  (separately handling proportional and linearly independent pairs).
* **K** (`transported_swap_exists_of_concentrated`, `fixed_target_swap_iff_compatible`):
  explicit separation between existence of an isomorphism `S_p : A → S_p(A)` to the transported
  target and compatibility with a specific fixed target presentation `B`.
* **Consolidated Theorem 5.1(1)** (`sharp_generalized_affine_rigidity`).

## Phase 4 — Universal Sharpness at `D = (q - 1) q^(d - 2)`
* `sharp_generalized_affine_rigidity_sharp`: for every admissible `(K, V)`, constructs valid
  presentations `A, B` and an abstract `Φ : BlockIso A B` with exact deletion count
  `D = (q - 1) q^(d - 2)` (`|D_A| = n_2(d, q)`) that cannot be represented as `L` or `L ∘ S_p`.
-/

namespace AffineRigidity

open scoped Classical

section MainRigidityDefs

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V] [DecidableEq V]

/-- Number of deleted projective directions `D = N_d(q) - |D_A|` of a presentation `A`. -/
noncomputable def deletionCount (A : Presentation K V) : ℕ :=
  Nproj (Fintype.card K) (Module.finrank K V) - A.dirs.card

/-- Concentration condition at a nonzero point `p ∈ X`: every retained direction not
    annihilating `p` carries refill `p`. -/
def IsConcentratedAt (A : Presentation K V) (p : Nonzero V) : Prop :=
  ∀ d ∈ A.dirs, d.rep p.val ≠ 0 → A.refill d = p

/-- `Φ : BlockIso A B` is represented by the semilinear automorphism `L ∈ ΓL(V)`. -/
def IsSemilinearMap {A B : Presentation K V} (Φ : BlockIso A B) (L : SemilinearAuto K V) : Prop :=
  ∀ x : Nonzero V, (Φ.toEquiv x).val = L.toEquiv x.val

/-- `Φ : BlockIso A B` is represented by `L ∘ S_p` (`L ∈ ΓL(V)` and exceptional swap `S_p`). -/
def IsSemilinearSwapMap {A B : Presentation K V} (Φ : BlockIso A B)
    (L : SemilinearAuto K V) (p : Nonzero V) : Prop :=
  ∀ x : Nonzero V, (Φ.toEquiv x).val = L.toEquiv (exceptionalSwap p x).val

/-- The identity semilinear automorphism `id ∈ ΓL(V)`. -/
def SemilinearAuto.id (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    SemilinearAuto K V where
  aut := RingEquiv.refl K
  toEquiv := AddEquiv.refl V
  map_smul' _ _ := rfl

end MainRigidityDefs

section Phase3Components

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V] [DecidableEq V]

/-- Every presentation satisfies `A.dirs.card ≤ N_d(q)`. -/
lemma card_dirs_le_Nproj_dim (A : Presentation K V) :
    A.dirs.card ≤ Nproj (Fintype.card K) (Module.finrank K V) := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hle : Module.finrank K (spanDirs A.dirs) ≤ Module.finrank K V := by
    calc Module.finrank K (spanDirs A.dirs)
        ≤ Module.finrank K (Module.Dual K V) := Submodule.finrank_le _
      _ = Module.finrank K V := Subspace.dual_finrank_eq
  exact (card_dirs_le_Nproj_finrank A.dirs).trans (Nproj_mono hq hle)

/-- Identity `N_d(q) = n_2(d, q) + (q - 1) * q^(d - 2)` for `d ≥ 2, q ≥ 2`. -/
lemma Nproj_dim_eq_nBound_two_add {d q : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d) :
    Nproj q d = nBound d q 2 + (q - 1) * q ^ (d - 2) := by
  unfold nBound
  have h1 : Nproj q d = q ^ (d - 1) + q ^ (d - 2) + Nproj q (d - 2) := by
    have hd1 : d = (d - 1) + 1 := by omega
    have hd2 : d - 1 = (d - 2) + 1 := by omega
    conv_lhs => rw [hd1, Nproj_succ_eq hq, hd2, Nproj_succ_eq hq]
    rw [← hd2, add_assoc]
  have h2 : q ^ (d - 1) = q * q ^ (d - 2) := by
    rw [show d - 1 = (d - 2) + 1 by omega, pow_succ, mul_comm]
  rw [h1, h2]
  zify [show 1 ≤ q by omega]
  ring

/-- **Phase 3A (Numerical Equivalence)**:
    In the admissible regime, `D < (q - 1) * q^(d - 2) ↔ n > n_2(d, q)`. -/
theorem deletionCount_lt_iff_card_dirs_gt_nBound_two (hAdm : Admissible K V)
    (A : Presentation K V) :
    deletionCount A < (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K V - 2) ↔
      nBound (Module.finrank K V) (Fintype.card K) 2 < A.dirs.card := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hd : 3 ≤ Module.finrank K V := by rcases hAdm with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hle := card_dirs_le_Nproj_dim A
  have hsum := Nproj_dim_eq_nBound_two_add (d := Module.finrank K V) (q := Fintype.card K) hq (by omega)
  unfold deletionCount
  omega

/-- Exact boundary identity: `D = (q - 1) * q^(d - 2) ↔ n = n_2(d, q)`. -/
theorem deletionCount_eq_iff_card_dirs_eq_nBound_two (hAdm : Admissible K V)
    (A : Presentation K V) :
    deletionCount A = (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K V - 2) ↔
      A.dirs.card = nBound (Module.finrank K V) (Fintype.card K) 2 := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hd : 3 ≤ Module.finrank K V := by rcases hAdm with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hle := card_dirs_le_Nproj_dim A
  have hsum := Nproj_dim_eq_nBound_two_add (d := Module.finrank K V) (q := Fintype.card K) hq (by omega)
  unfold deletionCount
  omega

/-- Helper: under `Admissible K V`, `2 * (k + ℓ + 1) < Fintype.card V` whenever `k + ℓ ≤ 6`
    (explicitly covering `q = 2, d = 4` as well as all `q ≥ 3, d ≥ 3` and `q = 2, d ≥ 5`). -/
lemma admissible_uniqueness_bound (hAdm : Admissible K V) {k ℓ : ℕ}
    (hk : k ≤ Module.finrank K V) (hℓ : ℓ ≤ Module.finrank K V) (hsum : k + ℓ ≤ 6) :
    2 * (k + ℓ + 1) < Fintype.card V := by
  rw [Module.card_eq_pow_finrank (K := K) (V := V)]
  apply uniqueness_bound_of_params
  rcases hAdm with ⟨hq3, hd3⟩ | ⟨hq2, hd4⟩
  · exact Or.inl ⟨hq3, hd3, hk, hℓ⟩
  · by_cases hd5 : 5 ≤ Module.finrank K V
    · exact Or.inr (Or.inl ⟨hq2, hd5, hk, hℓ⟩)
    · have hd4eq : Module.finrank K V = 4 := by omega
      exact Or.inr (Or.inr ⟨hq2, hd4eq, hsum⟩)

/-- **Phase 3B (At Most One Flipped Refill)**:
    Under `D < (q - 1) * q^(d - 2)` (equivalently `n > n_2(d, q)`), any abstract `BlockIso Φ`
    has at most one distinct flipped refill (`|Φ.flippedRefills| ≤ 1`). -/
theorem card_flippedRefills_le_one_of_high_density (hAdm : Admissible K V)
    {A B : Presentation K V} (Φ : BlockIso A B)
    (hD : deletionCount A < (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K V - 2)) :
    Φ.flippedRefills.card ≤ 1 := by
  have hn2 : nBound (Module.finrank K V) (Fintype.card K) 2 < A.dirs.card :=
    (deletionCount_lt_iff_card_dirs_gt_nBound_two hAdm A).mp hD
  by_contra hgt
  have hge2 : 2 ≤ Φ.flippedRefills.card := by omega
  have hle := Φ.card_dirs_le_nBound_of_le hAdm (k := 2) (by omega) hge2
  omega

/-- **Phase 3C (Zero-Flip Case)**:
    Under `D < (q - 1) * q^(d - 2)`, if `Φ.flippedRefills.card = 0`, then `Φ` is unflipped
    and represented by a semilinear automorphism `L ∈ ΓL(V)`. -/
theorem zero_flip_semilinear_of_high_density (hAdm : Admissible K V)
    {A B : Presentation K V} (Φ : BlockIso A B)
    (hD : deletionCount A < (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K V - 2))
    (hk0 : Φ.flippedRefills.card = 0) :
    Φ.IsUnflippedIso ∧ ∃ L : SemilinearAuto K V, IsSemilinearMap Φ L := by
  have hunf : Φ.IsUnflippedIso := by
    show Φ.flippedDirs = ∅
    rw [Finset.eq_empty_iff_forall_not_mem]
    intro d hd
    have hmem : A.refill d ∈ Φ.flippedRefills :=
      Finset.mem_image.mpr ⟨d, hd, rfl⟩
    have hpos : 0 < Φ.flippedRefills.card := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  have hn2 : nBound (Module.finrank K V) (Fintype.card K) 2 < A.dirs.card :=
    (deletionCount_lt_iff_card_dirs_gt_nBound_two hAdm A).mp hD
  have hB_lt : unflippedThreshold (Module.finrank K V) (Fintype.card K) <
      nBound (Module.finrank K V) (Fintype.card K) 2 :=
    unflippedThreshold_lt_nBound_two hAdm
  exact ⟨hunf, unflipped_blockIso_semilinear_of_gt_threshold hAdm Φ hunf (hB_lt.trans hn2)⟩

/-- **Phase 3D–F (One-Flip Case)**:
    Under `D < (q - 1) * q^(d - 2)`, if `Φ.flippedRefills.card = 1`, then there exist
    `p : Nonzero V` and `L : SemilinearAuto K V` such that:
    1. `IsConcentratedAt A p` (`∀ d ∈ A.dirs, d.rep p.val ≠ 0 → A.refill d = p`);
    2. `IsSemilinearSwapMap Φ L p` (`Φ = L ∘ S_p`). -/
theorem one_flip_semilinear_swap_of_high_density (hAdm : Admissible K V)
    {A B : Presentation K V} (Φ : BlockIso A B)
    (hD : deletionCount A < (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K V - 2))
    (hk1 : Φ.flippedRefills.card = 1) :
    ∃ (L : SemilinearAuto K V) (p : Nonzero V),
      IsConcentratedAt A p ∧ IsSemilinearSwapMap Φ L p := by
  let rs := Φ.orderedRefills hAdm
  have hlen : rs.length = 1 := by
    rw [BlockIso.orderedRefills_length, hk1]
  have hne : rs ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  obtain ⟨p, hp_eq⟩ : ∃ p : Nonzero V, rs = [p] := by
    cases h : rs with
    | nil => exact absurd h hne
    | cons a tl =>
      rw [h] at hlen
      cases tl with
      | nil => exact ⟨a, rfl⟩
      | cons _ _ => simp at hlen
  -- Phase 3D: Derive concentration at p from Theorem 3.4(2) typing
  have hlen' : (Φ.orderedRefills hAdm).length = 1 := hlen
  have hconc : IsConcentratedAt A p := by
    intro d hd hne0
    have htype_pos : 0 < Φ.dirType hAdm d := by
      have hiff := Φ.dirType_eval_ne_zero_iff hAdm hd (i := ⟨0, by omega⟩)
      have h0 : (Φ.orderedRefills hAdm)[0]'(by omega) = p := by
        simp only [show Φ.orderedRefills hAdm = [p] from hp_eq]; rfl
      exact hiff.mp (by rw [h0]; exact hne0)
    have hspec := Φ.dirType_pos_spec hAdm hd htype_pos
    have hle1 : Φ.dirType hAdm d ≤ 1 := by
      have := Φ.dirType_le hAdm d
      omega
    have hteq1 : Φ.dirType hAdm d = 1 := by omega
    have hrf := hspec.2.1
    have hidx : (Φ.orderedRefills hAdm)[Φ.dirType hAdm d - 1]'(by omega) = p := by
      simp only [hteq1, show Φ.orderedRefills hAdm = [p] from hp_eq]; rfl
    exact hrf.trans hidx
  -- Phase 3E: Use shifted-cycle factorization Φ = Ψ ∘ C_[p] = Ψ ∘ S_p
  obtain ⟨Ψ, hunf, hcomp, _⟩ := Φ.factor_shiftedCycle hAdm (Finset.card_pos.mp (by omega))
  -- Phase 3F: Residual unflipped Ψ has A.dirs.card > n_2 > B(d, q), hence Ψ = L ∈ ΓL(V)!
  have hn2 : nBound (Module.finrank K V) (Fintype.card K) 2 < A.dirs.card :=
    (deletionCount_lt_iff_card_dirs_gt_nBound_two hAdm A).mp hD
  have hB_lt : unflippedThreshold (Module.finrank K V) (Fintype.card K) <
      nBound (Module.finrank K V) (Fintype.card K) 2 :=
    unflippedThreshold_lt_nBound_two hAdm
  obtain ⟨L, hL⟩ := unflipped_blockIso_semilinear_of_gt_threshold hAdm Ψ hunf (hB_lt.trans hn2)
  refine ⟨L, p, hconc, fun x => ?_⟩
  have hx := hcomp x
  rw [hx, hL]
  congr 1
  -- Show (shiftedCycle (Φ.orderedRefills_nodup hAdm) x).val = (exceptionalSwap p x).val
  change shiftedCycleV rs x.val = exceptionalSwapV p x.val
  rw [hp_eq]
  rfl

/-- **Phase 3G–H (Mutual Exclusion of `L` and `L ∘ S_p`)**:
    In the admissible regime (explicitly including `q = 2, d = 4`), no `BlockIso` can be
    represented simultaneously as `L₁` and `L₂ ∘ S_p`. -/
theorem semilinear_and_swap_mutually_exclusive (hAdm : Admissible K V)
    {A B : Presentation K V} {Φ : BlockIso A B}
    {L₁ L₂ : SemilinearAuto K V} {p : Nonzero V}
    (h1 : IsSemilinearMap Φ L₁) (h2 : IsSemilinearSwapMap Φ L₂ p) :
    False := by
  have hd3 : 3 ≤ Module.finrank K V := by rcases hAdm with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hbound : 2 * (([] : List (Nonzero V)).length + ([p] : List (Nonzero V)).length + 1) <
      Fintype.card V :=
    admissible_uniqueness_bound hAdm (by simp) (by simp; omega) (by simp)
  have heq : ∀ x : Nonzero V,
      L₁.toEquiv (shiftedCycleV ([] : List (Nonzero V)) x.val) =
      L₂.toEquiv (shiftedCycleV [p] x.val) := fun x => (h1 x).symm.trans (h2 x)
  have hres := uniqueness_semilinear_shiftedCycle L₁ L₂ List.nodup_nil (List.nodup_singleton p)
    hbound heq
  exact List.noConfusion hres.1

/-- **Phase 3G–H (Uniqueness of Semilinear Representation `L`)**:
    In the admissible regime (including `q = 2, d = 4`), `L` is uniquely determined (both
    underlying additive equivalence and field automorphism). -/
theorem semilinear_unique (hAdm : Admissible K V)
    {A B : Presentation K V} {Φ : BlockIso A B}
    {L₁ L₂ : SemilinearAuto K V}
    (h1 : IsSemilinearMap Φ L₁) (h2 : IsSemilinearMap Φ L₂) :
    L₁.toEquiv = L₂.toEquiv ∧ L₁.aut = L₂.aut := by
  have hbound : 2 * (([] : List (Nonzero V)).length + ([] : List (Nonzero V)).length + 1) <
      Fintype.card V :=
    admissible_uniqueness_bound hAdm (by simp) (by simp) (by simp)
  have heq : ∀ x : Nonzero V,
      L₁.toEquiv (shiftedCycleV ([] : List (Nonzero V)) x.val) =
      L₂.toEquiv (shiftedCycleV ([] : List (Nonzero V)) x.val) := fun x => (h1 x).symm.trans (h2 x)
  have hres := uniqueness_semilinear_shiftedCycle L₁ L₂ List.nodup_nil List.nodup_nil hbound heq
  exact ⟨AddEquiv.ext hres.2.1, hres.2.2⟩

/-- **Phase 3G–H (Uniqueness of Semilinear Swap Representation `L ∘ S_p`)**:
    In the admissible regime (including `q = 2, d = 4`), `(L, p)` is uniquely determined
    (point `p`, additive equivalence `L.toEquiv`, and field automorphism `L.aut`). -/
theorem semilinear_swap_unique (hAdm : Admissible K V)
    {A B : Presentation K V} {Φ : BlockIso A B}
    {L₁ L₂ : SemilinearAuto K V} {p₁ p₂ : Nonzero V}
    (h1 : IsSemilinearSwapMap Φ L₁ p₁) (h2 : IsSemilinearSwapMap Φ L₂ p₂) :
    p₁ = p₂ ∧ L₁.toEquiv = L₂.toEquiv ∧ L₁.aut = L₂.aut := by
  have hd3 : 3 ≤ Module.finrank K V := by rcases hAdm with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hbound : 2 * (([p₁] : List (Nonzero V)).length + ([p₂] : List (Nonzero V)).length + 1) <
      Fintype.card V :=
    admissible_uniqueness_bound hAdm (by simp; omega) (by simp; omega) (by simp)
  have heq : ∀ x : Nonzero V,
      L₁.toEquiv (shiftedCycleV [p₁] x.val) =
      L₂.toEquiv (shiftedCycleV [p₂] x.val) := fun x => (h1 x).symm.trans (h2 x)
  have hres := uniqueness_semilinear_shiftedCycle L₁ L₂
    (List.nodup_singleton p₁) (List.nodup_singleton p₂) hbound heq
  have hp : p₁ = p₂ := List.cons.inj hres.1 |>.1
  exact ⟨hp, AddEquiv.ext hres.2.1, hres.2.2⟩

/-- **Phase 3I (Necessity of Concentration for `L ∘ S_p`)**:
    Under `Admissible K V` and `D < (q - 1) * q^(d - 2)`, any representation `Φ = L ∘ S_p`
    necessarily forces concentration of `A` at `p`. -/
theorem concentration_of_semilinear_swap (hAdm : Admissible K V)
    {A B : Presentation K V} {Φ : BlockIso A B}
    (hD : deletionCount A < (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K V - 2))
    {L : SemilinearAuto K V} {p : Nonzero V}
    (hswap : IsSemilinearSwapMap Φ L p) :
    IsConcentratedAt A p := by
  have hle1 := card_flippedRefills_le_one_of_high_density hAdm Φ hD
  by_cases hk0 : Φ.flippedRefills.card = 0
  · obtain ⟨_, L₀, hL₀⟩ := zero_flip_semilinear_of_high_density hAdm Φ hD hk0
    exact absurd hswap (fun hs => semilinear_and_swap_mutually_exclusive hAdm hL₀ hs)
  · have hk1 : Φ.flippedRefills.card = 1 := by omega
    obtain ⟨L', p', hconc', hswap'⟩ := one_flip_semilinear_swap_of_high_density hAdm Φ hD hk1
    have hp := (semilinear_swap_unique hAdm hswap hswap').1
    rwa [hp]

/-- Helper: the annihilator `{f : Dual K V | f v = 0}` of a nonzero vector `v` has finrank `d - 1`. -/
private lemma finrank_annihilator_singleton {v : V} (hv : v ≠ 0) :
    Module.finrank K (LinearMap.ker (LinearMap.applyₗ (R := K) (M := V) (M₂ := K) v)) =
      Module.finrank K V - 1 := by
  let ev : Module.Dual K V →ₗ[K] K := LinearMap.applyₗ v
  have hsurj : Function.Surjective ev := by
    let W := Submodule.span K (Set.range (fun _ : Unit => v))
    have hli : LinearIndependent K (fun _ : Unit => v) :=
      Fintype.linearIndependent_iff.mpr fun c hc () => by
        simp only [Finset.univ_unique, Finset.sum_singleton] at hc
        exact (smul_eq_zero.mp hc).resolve_right hv
    let bW : Basis Unit K W := Basis.span hli
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
    let proj : V →ₗ[K] W := Submodule.linearProjOfIsCompl W U hU
    intro c
    let f : Module.Dual K V := (bW.constr K (fun _ => c)).comp proj
    refine ⟨f, ?_⟩
    change (bW.constr K (fun _ => c)) (proj v) = c
    have hmem : v ∈ W := Submodule.subset_span ⟨(), rfl⟩
    have hproj : proj v = ⟨v, hmem⟩ := Submodule.linearProjOfIsCompl_apply_left hU ⟨v, hmem⟩
    have hb : bW () = ⟨v, hmem⟩ := Subtype.ext (Basis.span_apply hli ())
    rw [hproj, ← hb]
    exact Basis.constr_basis bW K (fun _ => c) ()
  have hrange : LinearMap.range ev = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrr := LinearMap.finrank_range_add_finrank_ker ev
  rw [hrange, finrank_top, Module.finrank_self, Subspace.dual_finrank_eq] at hrr
  change 1 + Module.finrank K (LinearMap.ker (LinearMap.applyₗ (R := K) (M := V) (M₂ := K) v)) =
    Module.finrank K V at hrr
  omega

/-- Helper: the joint annihilator `{f : Dual K V | f v₁ = 0 ∧ f v₂ = 0}` of two linearly
    independent vectors `v₁, v₂` has finrank `d - 2`. -/
private lemma finrank_annihilator_pair {v₁ v₂ : V}
    (hli : LinearIndependent K ![v₁, v₂]) :
    Module.finrank K
      (↥(LinearMap.ker (LinearMap.applyₗ (R := K) (M := V) (M₂ := K) v₁) ⊓
         LinearMap.ker (LinearMap.applyₗ (R := K) (M := V) (M₂ := K) v₂))) =
      Module.finrank K V - 2 := by
  let ev : Module.Dual K V →ₗ[K] (Fin 2 → K) :=
    { toFun := fun f i => f (![v₁, v₂] i)
      map_add' := fun f g => by ext i; simp
      map_smul' := fun c f => by ext i; simp }
  have hker : LinearMap.ker ev =
      LinearMap.ker (LinearMap.applyₗ (R := K) (M := V) (M₂ := K) v₁) ⊓
      LinearMap.ker (LinearMap.applyₗ (R := K) (M := V) (M₂ := K) v₂) := by
    ext f
    simp only [LinearMap.mem_ker, Submodule.mem_inf, LinearMap.applyₗ_apply_apply]
    constructor
    · intro hf
      exact ⟨congrFun hf 0, congrFun hf 1⟩
    · rintro ⟨h0, h1⟩
      ext i
      fin_cases i
      · exact h0
      · exact h1
  have hsurj : Function.Surjective ev := by
    intro y
    -- Extend ![v₁, v₂] to a linear map on V using hli
    let W := Submodule.span K (Set.range ![v₁, v₂])
    let bW : Basis (Fin 2) K W := Basis.span hli
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
    let proj : V →ₗ[K] W := Submodule.linearProjOfIsCompl W U hU
    let f : Module.Dual K V := (bW.constr K y).comp proj
    refine ⟨f, ?_⟩
    ext i
    change (bW.constr K y) (proj (![v₁, v₂] i)) = y i
    have hmem : ![v₁, v₂] i ∈ W := Submodule.subset_span ⟨i, rfl⟩
    have hproj : proj (![v₁, v₂] i) = ⟨![v₁, v₂] i, hmem⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hU ⟨![v₁, v₂] i, hmem⟩
    have hb : bW i = ⟨![v₁, v₂] i, hmem⟩ := Subtype.ext (Basis.span_apply hli i)
    rw [hproj, ← hb]
    exact Basis.constr_basis bW K y i
  have hrange : LinearMap.range ev = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrr := LinearMap.finrank_range_add_finrank_ker ev
  rw [hrange, finrank_top, Module.finrank_fin_fun, Subspace.dual_finrank_eq, hker] at hrr
  change 2 + Module.finrank K
    (↥(LinearMap.ker (LinearMap.applyₗ (R := K) (M := V) (M₂ := K) v₁) ⊓
       LinearMap.ker (LinearMap.applyₗ (R := K) (M := V) (M₂ := K) v₂))) =
    Module.finrank K V at hrr
  omega

/-- **Phase 3J (Uniqueness of the Concentration Point)**:
    Under `Admissible K V` and `D < (q - 1) * q^(d - 2)`, at most one point `p ∈ X` can
    satisfy the concentration condition `IsConcentratedAt A p` (handling proportional and
    linearly independent points separately). -/
theorem concentration_point_unique_of_high_density (hAdm : Admissible K V)
    {A : Presentation K V}
    (hD : deletionCount A < (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K V - 2))
    {p₁ p₂ : Nonzero V}
    (hc₁ : IsConcentratedAt A p₁) (hc₂ : IsConcentratedAt A p₂) :
    p₁ = p₂ := by
  letI : Fintype (Direction K V) := fintypeDirection
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hd : 3 ≤ Module.finrank K V := by rcases hAdm with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hn2 : nBound (Module.finrank K V) (Fintype.card K) 2 < A.dirs.card :=
    (deletionCount_lt_iff_card_dirs_gt_nBound_two hAdm A).mp hD
  by_contra hne
  -- Every d ∈ A.dirs must annihilate at least one of p₁, p₂ (otherwise p₁ = A.refill d = p₂)
  have hzero_or : ∀ d ∈ A.dirs, d.rep p₁.val = 0 ∨ d.rep p₂.val = 0 := by
    intro d hd
    by_contra hboth
    push_neg at hboth
    exact hne ((hc₁ d hd hboth.1).symm.trans (hc₂ d hd hboth.2))
  let W₁ : Submodule K (Module.Dual K V) :=
    LinearMap.ker (LinearMap.applyₗ (R := K) (M := V) (M₂ := K) p₁.val)
  let W₂ : Submodule K (Module.Dual K V) :=
    LinearMap.ker (LinearMap.applyₗ (R := K) (M := V) (M₂ := K) p₂.val)
  have hfin1 : Module.finrank K W₁ = Module.finrank K V - 1 :=
    finrank_annihilator_singleton p₁.property
  have hfin2 : Module.finrank K W₂ = Module.finrank K V - 1 :=
    finrank_annihilator_singleton p₂.property
  by_cases hprop : ∃ c : Kˣ, (c : K) • p₁.val = p₂.val
  · -- Case 1: p₁ and p₂ are proportional ⇒ every d ∈ A.dirs annihilates p₁ ⇒ n ≤ N_{d-1}(q) < n_2(d, q)
    rcases hprop with ⟨c, hc⟩
    have hsub : A.dirs ⊆ Finset.univ.filter (fun d : Direction K V => d.rep ∈ W₁) := by
      intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, W₁, LinearMap.mem_ker,
        LinearMap.applyₗ_apply_apply]
      rcases hzero_or d hd with h1 | h2
      · exact h1
      · rw [← hc, map_smul, smul_eq_mul] at h2
        exact (mul_eq_zero.mp h2).resolve_left (Units.ne_zero c)
    have hcard : A.dirs.card ≤ Nproj (Fintype.card K) (Module.finrank K V - 1) := by
      calc A.dirs.card
          ≤ (Finset.univ.filter (fun d : Direction K V => d.rep ∈ W₁)).card := Finset.card_le_card hsub
        _ = Nproj (Fintype.card K) (Module.finrank K W₁) := card_directions_in_submodule W₁
        _ = Nproj (Fintype.card K) (Module.finrank K V - 1) := by rw [hfin1]
    have hlt := (Nproj_pred_le_unflippedThreshold hq hd).trans_lt (unflippedThreshold_lt_nBound_two hAdm)
    omega
  · -- Case 2: p₁ and p₂ are linearly independent ⇒ A.dirs ⊆ dirs(W₁) ∪ dirs(W₂) ⇒
    -- A.dirs.card ≤ N_{d-1} + N_{d-1} - N_{d-2} = n_2(d, q), contradicting n > n_2(d, q)!
    have hli : LinearIndependent K ![p₁.val, p₂.val] := by
      rw [linearIndependent_fin2]
      refine ⟨p₂.property, fun a ha => ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at ha
      by_cases ha0 : a = 0
      · rw [ha0, zero_smul] at ha; exact absurd ha.symm p₁.property
      · exfalso
        apply hprop
        refine ⟨Units.mk0 a⁻¹ (inv_ne_zero ha0), ?_⟩
        simp only [Units.val_mk0]
        rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
    have hfin12 : Module.finrank K (↥(W₁ ⊓ W₂)) = Module.finrank K V - 2 :=
      finrank_annihilator_pair hli
    let S₁ : Finset (Direction K V) := Finset.univ.filter (fun d => d.rep ∈ W₁)
    let S₂ : Finset (Direction K V) := Finset.univ.filter (fun d => d.rep ∈ W₂)
    have hsub : A.dirs ⊆ S₁ ∪ S₂ := by
      intro d hd
      simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and,
        W₁, W₂, LinearMap.mem_ker, LinearMap.applyₗ_apply_apply]
      exact hzero_or d hd
    have hinter : S₁ ∩ S₂ = Finset.univ.filter (fun d : Direction K V => d.rep ∈ W₁ ⊓ W₂) := by
      ext d; simp [S₁, S₂, Submodule.mem_inf]
    have hcardS1 : S₁.card = Nproj (Fintype.card K) (Module.finrank K V - 1) := by
      rw [card_directions_in_submodule W₁, hfin1]
    have hcardS2 : S₂.card = Nproj (Fintype.card K) (Module.finrank K V - 1) := by
      rw [card_directions_in_submodule W₂, hfin2]
    have hcardS12 : (S₁ ∩ S₂).card = Nproj (Fintype.card K) (Module.finrank K V - 2) := by
      rw [hinter, card_directions_in_submodule (W₁ ⊓ W₂), hfin12]
    have hunion := Finset.card_union_add_card_inter S₁ S₂
    have hcard_le : A.dirs.card ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
    have hn2_eq : 2 * Nproj (Fintype.card K) (Module.finrank K V - 1) =
        nBound (Module.finrank K V) (Fintype.card K) 2 +
          Nproj (Fintype.card K) (Module.finrank K V - 2) := by
      unfold nBound
      rw [show Module.finrank K V - 1 = (Module.finrank K V - 2) + 1 by omega, Nproj_succ_eq hq]
      ring
    omega

/-- **Phase 3K.1 (Transported-Target Swap Existence)**:
    Whenever `A` is concentrated at `p ∈ X`, `[p]` satisfies `SatisfiesHierarchyTyping A [p]`,
    and therefore `S_p = shiftedCycle [p]` always yields a genuine `BlockIso A (S_p(A))` to the
    **transported target** presentation `A.transportByCycle`. -/
lemma satisfiesHierarchyTyping_singleton_of_concentrated
    {A : Presentation K V} {p : Nonzero V} (hc : IsConcentratedAt A p) :
    SatisfiesHierarchyTyping A [p] := by
  intro d hd
  by_cases h0 : d.rep p.val = 0
  · left
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact h0
  · right
    refine ⟨0, by simp, ?_, ?_, ?_⟩
    · simpa using hc d hd h0
    · intro i hi hle
      have hi0 : i = 0 := by omega
      subst hi0; simp [hc d hd h0]
    · intro i hi hgt
      simp at hi; omega

/-- Transported-target swap isomorphism `S_p : A → S_p(A)` induced by concentration at `p`. -/
noncomputable def transportedSwapIso {A : Presentation K V} {p : Nonzero V}
    (hc : IsConcentratedAt A p) :
    BlockIso A (A.transportByCycle (List.nodup_singleton p) (List.cons_ne_nil p [])
      (satisfiesHierarchyTyping_singleton_of_concentrated hc)) :=
  shiftedCycleIso A (List.nodup_singleton p) (List.cons_ne_nil p [])
    (satisfiesHierarchyTyping_singleton_of_concentrated hc)

/-- **Phase 3K.2 (Fixed-Target Compatibility vs. Transported-Target Existence)**:
    For a **specific fixed target** presentation `B` and a semilinear automorphism `L ∈ ΓL(V)`
    whose partition map sends `A.dirs` bijectively onto `B.dirs` via `ρ`, the composite
    `L ∘ S_p` maps `A.blocks` onto `B.blocks` if and only if the fixed-target refill
    compatibility condition `∀ d ∈ A.dirs, L.toEquiv (exceptionalSwap p (A.refill d)).val = (B.refill (ρ d)).val`
    holds. -/
theorem fixed_target_swap_iff_compatible (hAdm : Admissible K V)
    {A B : Presentation K V} {p : Nonzero V} (hc : IsConcentratedAt A p)
    (L : SemilinearAuto K V) (ρ : Direction K V → Direction K V)
    (hpres : PreservesHyperplanePartitions L.toEquiv.toEquiv A.dirs B.dirs ρ) :
    A.blocks.image
      (Finset.map ((exceptionalSwap p).trans (restrictNonzero L.toEquiv.toEquiv hpres.1)).toEmbedding) =
        B.blocks ↔
      ∀ d ∈ A.dirs, L.toEquiv (exceptionalSwap p (A.refill d)).val = (B.refill (ρ d)).val :=
  preserves_blocks_composite_cycle_iff hAdm (List.nodup_singleton p) (List.cons_ne_nil p [])
    (satisfiesHierarchyTyping_singleton_of_concentrated hc) L.toEquiv.toEquiv ρ hpres

end Phase3Components

section ConsolidatedTheorem51_1_And_Sharpness

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V] [DecidableEq V]

/-- **THEOREM 5.1(1) — SHARP GENERALIZED AFFINE RIGIDITY (HIGH DENSITY)**
    (`Affine_Rigidity_v2_1.pdf`, Section 5, Theorem 5.1(1)).

    Starting **exclusively** from:
    * an admissible finite field `K` and finite-dimensional `K`-vector space `V`
      (`(q ≥ 3 ∧ d ≥ 3) ∨ (q = 2 ∧ d ≥ 4)`),
    * two valid presentations `A, B : Presentation K V`,
    * an abstract unordered block-family isomorphism `Φ : BlockIso A B`, and
    * the strict deletion bound `D = N_d(q) - |D_A| < (q - 1) * q^(d - 2)`
      (equivalently `|D_A| > n_2(d, q)`),

    proves unconditionally:
    1. **Exact Dichotomy & Mutual Exclusion**: `Φ` is represented either by a semilinear
       automorphism `L ∈ ΓL(V)` (and by no `L' ∘ S_p`), OR by `L ∘ S_p` with concentration of `A`
       at `p` (and by no `L' ∈ ΓL(V)`).
    2. **Uniqueness of Semilinear Form**: any two semilinear representations `L₁, L₂` of `Φ`
       have identical `toEquiv` and `aut`.
    3. **Uniqueness & Concentration Necessity of Swap Form**: any representation `Φ = L ∘ S_p`
       forces `IsConcentratedAt A p`, and any two representations `(L₁, p₁), (L₂, p₂)` satisfy
       `p₁ = p₂`, `L₁.toEquiv = L₂.toEquiv`, and `L₁.aut = L₂.aut`.
    4. **Uniqueness of Concentration Point**: at most one point `p ∈ X` satisfies
       `IsConcentratedAt A p`. -/
theorem sharp_generalized_affine_rigidity (hAdm : Admissible K V)
    {A B : Presentation K V} (Φ : BlockIso A B)
    (hD : deletionCount A < (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K V - 2)) :
    -- (1) Exact dichotomy with mutual exclusion
    (((∃ L : SemilinearAuto K V, IsSemilinearMap Φ L) ∧
        ¬ ∃ (L : SemilinearAuto K V) (p : Nonzero V), IsSemilinearSwapMap Φ L p) ∨
     ((∃ (L : SemilinearAuto K V) (p : Nonzero V),
        IsSemilinearSwapMap Φ L p ∧ IsConcentratedAt A p) ∧
        ¬ ∃ L : SemilinearAuto K V, IsSemilinearMap Φ L)) ∧
    -- (2) Uniqueness of semilinear representation
    (∀ L₁ L₂ : SemilinearAuto K V,
      IsSemilinearMap Φ L₁ → IsSemilinearMap Φ L₂ →
      L₁.toEquiv = L₂.toEquiv ∧ L₁.aut = L₂.aut) ∧
    -- (3) Concentration necessity and uniqueness of swap representation
    (∀ (L : SemilinearAuto K V) (p : Nonzero V),
      IsSemilinearSwapMap Φ L p → IsConcentratedAt A p) ∧
    (∀ (L₁ L₂ : SemilinearAuto K V) (p₁ p₂ : Nonzero V),
      IsSemilinearSwapMap Φ L₁ p₁ → IsSemilinearSwapMap Φ L₂ p₂ →
      p₁ = p₂ ∧ L₁.toEquiv = L₂.toEquiv ∧ L₁.aut = L₂.aut) ∧
    -- (4) At most one concentration point p ∈ X exists for A
    (∀ p₁ p₂ : Nonzero V, IsConcentratedAt A p₁ → IsConcentratedAt A p₂ → p₁ = p₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hle1 := card_flippedRefills_le_one_of_high_density hAdm Φ hD
    by_cases hk0 : Φ.flippedRefills.card = 0
    · left
      obtain ⟨_, L, hL⟩ := zero_flip_semilinear_of_high_density hAdm Φ hD hk0
      refine ⟨⟨L, hL⟩, ?_⟩
      rintro ⟨L', p, hswap⟩
      exact semilinear_and_swap_mutually_exclusive hAdm hL hswap
    · right
      have hk1 : Φ.flippedRefills.card = 1 := by omega
      obtain ⟨L, p, hconc, hswap⟩ := one_flip_semilinear_swap_of_high_density hAdm Φ hD hk1
      refine ⟨⟨L, p, hswap, hconc⟩, ?_⟩
      rintro ⟨L', hL'⟩
      exact semilinear_and_swap_mutually_exclusive hAdm hL' hswap
  · intro L₁ L₂ h1 h2
    exact semilinear_unique hAdm h1 h2
  · intro L p hswap
    exact concentration_of_semilinear_swap hAdm hD hswap
  · intro L₁ L₂ p₁ p₂ h1 h2
    exact semilinear_swap_unique hAdm h1 h2
  · intro p₁ p₂ hc₁ hc₂
    exact concentration_point_unique_of_high_density hAdm hD hc₁ hc₂

/-- **PHASE 4 — UNIVERSAL SHARPNESS AT THE EXACT BOUNDARY `D = (q - 1) * q^(d - 2)`**:
    For every admissible finite field `K` and finite-dimensional `K`-vector space `V`, there
    exist valid presentations `A, B : Presentation K V` and an abstract block-family isomorphism
    `Φ : BlockIso A B` such that:
    1. `deletionCount A = (q - 1) * q^(d - 2)` (equivalently `A.dirs.card = n_2(d, q)`);
    2. `Φ` is NOT represented by any `L ∈ ΓL(V)`;
    3. `Φ` is NOT represented by any `L ∘ S_p` (`L ∈ ΓL(V)`, `p ∈ X`).

    Hence the strict inequality `D < (q - 1) * q^(d - 2)` in `sharp_generalized_affine_rigidity`
    is universally optimal across the entire admissible regime. -/
theorem sharp_generalized_affine_rigidity_sharp (hAdm : Admissible K V) :
    ∃ (A B : Presentation K V) (Φ : BlockIso A B),
      deletionCount A = (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K V - 2) ∧
      A.dirs.card = nBound (Module.finrank K V) (Fintype.card K) 2 ∧
      (¬ ∃ L : SemilinearAuto K V, IsSemilinearMap Φ L) ∧
      (¬ ∃ (L : SemilinearAuto K V) (p : Nonzero V), IsSemilinearSwapMap Φ L p) := by
  have hd3 : 3 ≤ Module.finrank K V := by rcases hAdm with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have h2d : 2 ≤ Module.finrank K V := by omega
  let rs := stdIndepTuple K V h2d
  have hlen : rs.length = 2 := stdIndepTuple_length h2d
  have hne : rs ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hnd : rs.Nodup := stdIndepTuple_nodup h2d
  have hli := stdIndepTuple_linearIndependent (K := K) (V := V) h2d
  let A := extremalPresentation hne hli
  have htype := extremalPresentation_satisfiesTyping hne hli
  let B := A.transportByCycle hnd hne htype
  let Φ := shiftedCycleIso A hnd hne htype
  have hcard : A.dirs.card = nBound (Module.finrank K V) (Fintype.card K) 2 := by
    change (allowedDirs K rs).card = nBound (Module.finrank K V) (Fintype.card K) 2
    rw [card_allowedDirs hli, hlen]
  have hdel : deletionCount A = (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K V - 2) :=
    (deletionCount_eq_iff_card_dirs_eq_nBound_two hAdm A).mpr hcard
  refine ⟨A, B, Φ, hdel, hcard, ?_, ?_⟩
  · -- Cannot be represented as L ∈ ΓL(V): id ∘ C_{rs} = L ∘ C_[] forces rs = [], contradicting rs.length = 2
    rintro ⟨L, hL⟩
    have hbound : 2 * (rs.length + ([] : List (Nonzero V)).length + 1) < Fintype.card V :=
      admissible_uniqueness_bound hAdm (by omega) (by simp) (by simp [hlen])
    have heq : ∀ x : Nonzero V,
        (SemilinearAuto.id K V).toEquiv (shiftedCycleV rs x.val) =
        L.toEquiv (shiftedCycleV ([] : List (Nonzero V)) x.val) := fun x => hL x
    have hrs_nil := (uniqueness_semilinear_shiftedCycle (SemilinearAuto.id K V) L
      hnd List.nodup_nil hbound heq).1
    rw [hrs_nil] at hlen
    simp at hlen
  · -- Cannot be represented as L ∘ S_p: id ∘ C_{rs} = L ∘ C_[p] forces rs = [p], contradicting rs.length = 2
    rintro ⟨L, p, hswap⟩
    have hbound : 2 * (rs.length + ([p] : List (Nonzero V)).length + 1) < Fintype.card V :=
      admissible_uniqueness_bound hAdm (by omega) (by simp; omega) (by simp [hlen])
    have heq : ∀ x : Nonzero V,
        (SemilinearAuto.id K V).toEquiv (shiftedCycleV rs x.val) =
        L.toEquiv (shiftedCycleV [p] x.val) := fun x => hswap x
    have hrs_sing := (uniqueness_semilinear_shiftedCycle (SemilinearAuto.id K V) L
      hnd (List.nodup_singleton p) hbound heq).1
    rw [hrs_sing] at hlen
    simp at hlen

end ConsolidatedTheorem51_1_And_Sharpness

end AffineRigidity
