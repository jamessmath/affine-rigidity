import AffineRigidity.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Card

set_option linter.unusedSectionVars false

/-!
# Hyperplane and Refilled Block Cardinalities (Phase 3A & 3B)

Establishes all finite-geometry cardinality formulas required for Lemmas 3.1–3.3
and Theorem 3.4 in the admissible regime:
* General linear-map fiber cardinality over a finite field.
* Cardinalities of `levelV`, `intactBlock`, `puncturedKer`, and `paddedBlock`.
* Surjectivity of `(d₁.rep, d₂.rep)` for distinct directions `d₁ ≠ d₂` and
  intersection cardinalities of pairs of intact / padded blocks.
* Rank `r ∈ {2, 3}` and triple intersection cardinalities for three pairwise
  distinct directions `d₁, d₂, d₃`.
* Admissible parameter inequalities (`m ≥ 3`, `m - 1 ≥ 2`, `m + 1 < q^(d - 1)`).
-/

namespace AffineRigidity

open scoped Classical

section AdmissibleArith

variable {K : Type*} [Field K] [Fintype K]
variable {V : Type*} [AddCommGroup V] [Module K V]

lemma admissible_two_le_card (hAdm : Admissible K V) : 2 ≤ Fintype.card K := by
  rcases hAdm with ⟨hq, _⟩ | ⟨hq, _⟩ <;> omega

lemma admissible_three_le_dim (hAdm : Admissible K V) : 3 ≤ Module.finrank K V := by
  rcases hAdm with ⟨_, hd⟩ | ⟨_, hd⟩ <;> omega

lemma mParam_mul_q (hAdm : Admissible K V) :
    Fintype.card K * mParam K V = (Fintype.card K) ^ (Module.finrank K V - 1) := by
  have hd : 3 ≤ Module.finrank K V := admissible_three_le_dim hAdm
  unfold mParam
  have hsub : Module.finrank K V - 1 = (Module.finrank K V - 2) + 1 := by omega
  rw [hsub, pow_succ', mul_comm]

lemma three_le_mParam (hAdm : Admissible K V) : 3 ≤ mParam K V := by
  unfold mParam
  rcases hAdm with ⟨hq, hd⟩ | ⟨hq, hd⟩
  · have h1 : 1 ≤ Module.finrank K V - 2 := by omega
    calc 3 ≤ Fintype.card K := hq
      _ = (Fintype.card K) ^ 1 := (pow_one _).symm
      _ ≤ (Fintype.card K) ^ (Module.finrank K V - 2) := Nat.pow_le_pow_right (by omega) h1
  · rw [hq]
    have h2 : 2 ≤ Module.finrank K V - 2 := by omega
    calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (Module.finrank K V - 2) := Nat.pow_le_pow_right (by norm_num) h2

lemma two_le_mParam_sub_one (hAdm : Admissible K V) : 2 ≤ mParam K V - 1 := by
  have := three_le_mParam hAdm
  omega

lemma mParam_add_one_lt_blockCard (hAdm : Admissible K V) :
    mParam K V + 1 < (Fintype.card K) ^ (Module.finrank K V - 1) := by
  rw [← mParam_mul_q hAdm]
  have hq : 2 ≤ Fintype.card K := admissible_two_le_card hAdm
  have hm : 3 ≤ mParam K V := three_le_mParam hAdm
  nlinarith

end AdmissibleArith

section LinearFiberCard

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V] [DecidableEq V]
variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Fintype W] [DecidableEq W]

/-- Cardinality of a finite-dimensional vector space over a finite field is `q ^ dim`. -/
lemma card_eq_pow_finrank_subspace (S : Submodule K V) :
    Fintype.card S = (Fintype.card K) ^ (Module.finrank K S) :=
  Module.card_eq_pow_finrank (K := K) (V := S)

/-- A nonempty fiber of a linear map has the same cardinality as its kernel. -/
lemma card_filter_linearMap_eq_of_mem_range (L : V →ₗ[K] W) {y : W}
    (hy : y ∈ LinearMap.range L) :
    (Finset.univ.filter (fun x : V => L x = y)).card = Fintype.card (LinearMap.ker L) := by
  rcases hy with ⟨x₀, rfl⟩
  symm
  rw [← Finset.card_univ]
  refine Finset.card_bij (fun (v : LinearMap.ker L) _ => x₀ + v.val) ?_ ?_ ?_
  · intro v _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_add,
      LinearMap.mem_ker.mp v.property, add_zero]
  · intro v₁ _ v₂ _ h
    exact Subtype.ext (add_left_cancel h)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨⟨x - x₀, ?_⟩, Finset.mem_univ _, add_sub_cancel x₀ x⟩
    simp only [LinearMap.mem_ker, map_sub, hx, sub_self]

/-- An empty fiber of a linear map has cardinality 0. -/
lemma card_filter_linearMap_eq_zero_of_not_mem_range (L : V →ₗ[K] W) {y : W}
    (hy : y ∉ LinearMap.range L) :
    (Finset.univ.filter (fun x : V => L x = y)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ h
  exact hy ⟨x, h⟩

/-- Fiber cardinality formula in terms of `finrank (range L)`. -/
lemma card_filter_linearMap_eq_pow (L : V →ₗ[K] W) {y : W} (hy : y ∈ LinearMap.range L) :
    (Finset.univ.filter (fun x : V => L x = y)).card =
      (Fintype.card K) ^ (Module.finrank K V - Module.finrank K (LinearMap.range L)) := by
  rw [card_filter_linearMap_eq_of_mem_range L hy, card_eq_pow_finrank_subspace]
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  congr 1
  omega

/-- Fiber cardinality for a surjective linear map: `q ^ (dim V - dim W)`. -/
lemma card_filter_linearMap_eq_of_surjective (L : V →ₗ[K] W) (hsurj : Function.Surjective L)
    (y : W) :
    (Finset.univ.filter (fun x : V => L x = y)).card =
      (Fintype.card K) ^ (Module.finrank K V - Module.finrank K W) := by
  have hy : y ∈ LinearMap.range L := hsurj y
  rw [card_filter_linearMap_eq_pow L hy]
  have hrange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [hrange, finrank_top]

/-- Cardinality of a `Nonzero V` filter agrees with the `V` filter when `0` fails the predicate. -/
lemma card_nonzero_filter_eq_of_not_zero (P : V → Prop) [DecidablePred P] (h0 : ¬ P 0) :
    (Finset.univ.filter (fun x : Nonzero V => P x.val)).card =
      (Finset.univ.filter P).card := by
  refine Finset.card_bij (fun (x : Nonzero V) _ => x.val) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx
  · intro x₁ _ x₂ _ h
    exact Subtype.ext h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
    exact ⟨⟨x, hx0⟩, by simp [hx], rfl⟩

/-- Cardinality of a `Nonzero V` filter is `card - 1` when `0` satisfies the predicate. -/
lemma card_nonzero_filter_eq_sub_one_of_zero (P : V → Prop) [DecidablePred P] (h0 : P 0) :
    (Finset.univ.filter (fun x : Nonzero V => P x.val)).card =
      (Finset.univ.filter P).card - 1 := by
  have h0mem : (0 : V) ∈ Finset.univ.filter P := by simp [h0]
  rw [← Finset.card_erase_of_mem h0mem]
  refine Finset.card_bij (fun (x : Nonzero V) _ => x.val) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [Finset.mem_erase, x.property, hx]
  · intro x₁ _ x₂ _ h
    exact Subtype.ext h
  · intro x hx
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨⟨x, hx.1⟩, by simp [hx.2], rfl⟩

end LinearFiberCard

section OneDirection

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V] [DecidableEq V]

lemma Direction.rep_surjective (d : Direction K V) : Function.Surjective d.rep := by
  have hne : ∃ v : V, d.rep v ≠ 0 := by
    by_contra h
    push_neg at h
    exact d.rep_nonzero (LinearMap.ext h)
  rcases hne with ⟨v, hv⟩
  intro a
  refine ⟨(a * (d.rep v)⁻¹) • v, ?_⟩
  rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv, mul_one]

lemma card_levelV (d : Direction K V) (a : K) :
    (levelV d a).card = (Fintype.card K) ^ (Module.finrank K V - 1) := by
  unfold levelV
  have h := card_filter_linearMap_eq_of_surjective d.rep d.rep_surjective a
  simpa [Module.finrank_self] using h

lemma card_intactBlock (d : Direction K V) (a : Kˣ) :
    (intactBlock d a).card = (Fintype.card K) ^ (Module.finrank K V - 1) := by
  unfold intactBlock
  rw [card_nonzero_filter_eq_of_not_zero (fun x => d.rep x = (a : K)) (by simp [a.ne_zero.symm])]
  exact card_levelV d (a : K)

lemma card_puncturedKer (d : Direction K V) :
    (puncturedKer d).card = (Fintype.card K) ^ (Module.finrank K V - 1) - 1 := by
  unfold puncturedKer
  rw [card_nonzero_filter_eq_sub_one_of_zero (fun x => d.rep x = 0) (by simp)]
  exact congrArg (· - 1) (card_levelV d 0)

lemma card_paddedBlock (d : Direction K V) {t : Nonzero V} (ht : d.rep t.val ≠ 0) :
    (paddedBlock d t).card = (Fintype.card K) ^ (Module.finrank K V - 1) := by
  unfold paddedBlock
  have hnotmem : t ∉ puncturedKer d := by
    simp [puncturedKer, ht]
  rw [Finset.card_insert_of_not_mem hnotmem, card_puncturedKer]
  have hpos : 1 ≤ (Fintype.card K) ^ (Module.finrank K V - 1) :=
    Nat.one_le_pow _ _ Fintype.card_pos
  omega

/-- Within a single direction, distinct intact levels are disjoint. -/
lemma disjoint_intactBlock_of_ne (d : Direction K V) {a b : Kˣ} (hab : a ≠ b) :
    Disjoint (intactBlock d a) (intactBlock d b) := by
  rw [Finset.disjoint_left]
  intro x ha hb
  simp only [intactBlock, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact hab (Units.ext (ha.symm.trans hb))

/-- Within a single direction, `P_{d,t}` is disjoint from every center `H_{d,a}` (`a ≠ d(t)`). -/
lemma disjoint_paddedBlock_intactBlock (d : Direction K V) {t : Nonzero V} {a : Kˣ}
    (hne : d.rep t.val ≠ (a : K)) :
    Disjoint (paddedBlock d t) (intactBlock d a) := by
  rw [Finset.disjoint_left]
  intro x hp hi
  simp only [paddedBlock, puncturedKer, intactBlock, Finset.mem_insert,
    Finset.mem_filter, Finset.mem_univ, true_and] at hp hi
  rcases hp with rfl | h0
  · exact hne hi
  · exact a.ne_zero (hi.symm.trans h0)

/-- Within a single direction, `P_{d,t} ∩ H_{d, d(t)} = {t}`. -/
lemma paddedBlock_inter_intactBlock_eq_singleton (d : Direction K V) {t : Nonzero V} {a : Kˣ}
    (heq : d.rep t.val = (a : K)) :
    paddedBlock d t ∩ intactBlock d a = {t} := by
  ext x
  simp only [paddedBlock, puncturedKer, intactBlock, Finset.mem_inter, Finset.mem_insert,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | h0, hi⟩
    · rfl
    · exfalso; exact a.ne_zero (hi.symm.trans h0)
  · rintro rfl
    exact ⟨Or.inl rfl, heq⟩

end OneDirection

section TwoDirections

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V] [DecidableEq V]

/-- If `d₁ ≠ d₂`, there exists a vector in `ker d₂ \ ker d₁`. -/
lemma exists_ne_zero_and_eq_zero_of_ne {d₁ d₂ : Direction K V} (hne : d₁ ≠ d₂) :
    ∃ u : V, d₁.rep u ≠ 0 ∧ d₂.rep u = 0 := by
  by_contra h
  push_neg at h
  rcases d₂.rep_surjective 1 with ⟨v₀, hv₀⟩
  have hmul : ∀ x : V, d₁.rep x = d₁.rep v₀ * d₂.rep x := by
    intro x
    have hker : d₂.rep (x - d₂.rep x • v₀) = 0 := by
      simp [hv₀]
    have h1 : d₁.rep (x - d₂.rep x • v₀) = 0 := by
      by_contra hne1
      exact h (x - d₂.rep x • v₀) hne1 hker
    simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h1
    rw [h1, mul_comm]
  have hc0 : d₁.rep v₀ ≠ 0 := by
    intro h0
    apply d₁.rep_nonzero
    ext x
    simp [hmul x, h0]
  apply (Direction.ne_iff_not_exists_smul.mp hne)
  refine ⟨(Units.mk0 (d₁.rep v₀) hc0)⁻¹, ?_⟩
  ext x
  simp only [LinearMap.smul_apply, Units.smul_def, smul_eq_mul, Units.val_inv_eq_inv_val,
    Units.val_mk0, hmul x, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]

/-- The paired evaluation map `x ↦ (d₁.rep x, d₂.rep x)` is surjective whenever `d₁ ≠ d₂`. -/
lemma pairEval_surjective {d₁ d₂ : Direction K V} (hne : d₁ ≠ d₂) :
    Function.Surjective (d₁.rep.prod d₂.rep) := by
  obtain ⟨u, hu1, hu2⟩ := exists_ne_zero_and_eq_zero_of_ne hne
  obtain ⟨v, hv2, hv1⟩ := exists_ne_zero_and_eq_zero_of_ne hne.symm
  intro ⟨a, b⟩
  refine ⟨(a * (d₁.rep u)⁻¹) • u + (b * (d₂.rep v)⁻¹) • v, ?_⟩
  ext
  · simp [hu2, hv1, mul_assoc, inv_mul_cancel₀ hu1]
  · simp [hu2, hv1, mul_assoc, inv_mul_cancel₀ hv2]

/-- Cardinality of `{x ∈ V | d₁.rep x = a ∧ d₂.rep x = b}` is `m = q^(d - 2)` for `d₁ ≠ d₂`. -/
lemma card_inter_levelV {d₁ d₂ : Direction K V} (hne : d₁ ≠ d₂) (a b : K) :
    (Finset.univ.filter (fun x : V => d₁.rep x = a ∧ d₂.rep x = b)).card = mParam K V := by
  have h := card_filter_linearMap_eq_of_surjective (d₁.rep.prod d₂.rep) (pairEval_surjective hne) (a, b)
  have hdim : Module.finrank K (K × K) = 2 := by
    simp [Module.finrank_prod, Module.finrank_self]
  rw [hdim] at h
  convert h using 2
  ext x
  simp [Prod.ext_iff]

/-- `|H_{d₁, a} ∩ H_{d₂, b}| = m` for distinct directions `d₁ ≠ d₂`. -/
lemma card_intactBlock_inter_intactBlock {d₁ d₂ : Direction K V} (hne : d₁ ≠ d₂) (a b : Kˣ) :
    (intactBlock d₁ a ∩ intactBlock d₂ b).card = mParam K V := by
  have hfilter : intactBlock d₁ a ∩ intactBlock d₂ b =
      Finset.univ.filter (fun x : Nonzero V => d₁.rep x.val = (a : K) ∧ d₂.rep x.val = (b : K)) := by
    ext x; simp [intactBlock]
  rw [hfilter, card_nonzero_filter_eq_of_not_zero
    (fun x => d₁.rep x = (a : K) ∧ d₂.rep x = (b : K)) (by simp [a.ne_zero.symm])]
  exact card_inter_levelV hne (a : K) (b : K)

/-- `|(ker d₁ \ {0}) ∩ H_{d₂, b}| = m` for `d₁ ≠ d₂`. -/
lemma card_puncturedKer_inter_intactBlock {d₁ d₂ : Direction K V} (hne : d₁ ≠ d₂) (b : Kˣ) :
    (puncturedKer d₁ ∩ intactBlock d₂ b).card = mParam K V := by
  have hfilter : puncturedKer d₁ ∩ intactBlock d₂ b =
      Finset.univ.filter (fun x : Nonzero V => d₁.rep x.val = 0 ∧ d₂.rep x.val = (b : K)) := by
    ext x; simp [puncturedKer, intactBlock]
  rw [hfilter, card_nonzero_filter_eq_of_not_zero
    (fun x => d₁.rep x = 0 ∧ d₂.rep x = (b : K)) (by simp [b.ne_zero.symm])]
  exact card_inter_levelV hne 0 (b : K)

/-- `|P_{d₁, t} ∩ H_{d₂, b}| = m + [d₂(t) = b]` for `d₁ ≠ d₂` and admissible `t`. -/
lemma card_paddedBlock_inter_intactBlock {d₁ d₂ : Direction K V} (hne : d₁ ≠ d₂)
    {t : Nonzero V} (ht : d₁.rep t.val ≠ 0) (b : Kˣ) :
    (paddedBlock d₁ t ∩ intactBlock d₂ b).card =
      mParam K V + (if d₂.rep t.val = (b : K) then 1 else 0) := by
  unfold paddedBlock
  by_cases hb : d₂.rep t.val = (b : K)
  · have ht_mem : t ∈ intactBlock d₂ b := by simp [intactBlock, hb]
    have ht_not : t ∉ puncturedKer d₁ ∩ intactBlock d₂ b := by
      simp [puncturedKer, ht]
    have heq : insert t (puncturedKer d₁) ∩ intactBlock d₂ b =
        insert t (puncturedKer d₁ ∩ intactBlock d₂ b) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hxb⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hxb⟩
      · rintro (rfl | ⟨hx, hxb⟩)
        · exact ⟨Or.inl rfl, ht_mem⟩
        · exact ⟨Or.inr hx, hxb⟩
    rw [heq, Finset.card_insert_of_not_mem ht_not, card_puncturedKer_inter_intactBlock hne b,
      if_pos hb]
  · have ht_nmem : t ∉ intactBlock d₂ b := by simp [intactBlock, hb]
    have heq : insert t (puncturedKer d₁) ∩ intactBlock d₂ b =
        puncturedKer d₁ ∩ intactBlock d₂ b := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hxb⟩
        · exact absurd hxb ht_nmem
        · exact ⟨hx, hxb⟩
      · rintro ⟨hx, hxb⟩
        exact ⟨Or.inr hx, hxb⟩
    rw [heq, card_puncturedKer_inter_intactBlock hne b, if_neg hb, add_zero]

/-- `|(ker d₁ \ {0}) ∩ (ker d₂ \ {0})| = m - 1` for `d₁ ≠ d₂`. -/
lemma card_puncturedKer_inter_puncturedKer {d₁ d₂ : Direction K V} (hne : d₁ ≠ d₂) :
    (puncturedKer d₁ ∩ puncturedKer d₂).card = mParam K V - 1 := by
  have hfilter : puncturedKer d₁ ∩ puncturedKer d₂ =
      Finset.univ.filter (fun x : Nonzero V => d₁.rep x.val = 0 ∧ d₂.rep x.val = 0) := by
    ext x; simp [puncturedKer]
  rw [hfilter, card_nonzero_filter_eq_sub_one_of_zero
    (fun x => d₁.rep x = 0 ∧ d₂.rep x = 0) (by simp)]
  exact congrArg (· - 1) (card_inter_levelV hne 0 0)

/-- Exact formula for `|P_{d₁, t₁} ∩ P_{d₂, t₂}|` when `d₁ ≠ d₂` and `t₁ ≠ t₂`. -/
lemma card_paddedBlock_inter_paddedBlock_of_ne {d₁ d₂ : Direction K V} (hne : d₁ ≠ d₂)
    {t₁ t₂ : Nonzero V} (ht₁ : d₁.rep t₁.val ≠ 0) (ht₂ : d₂.rep t₂.val ≠ 0) (htne : t₁ ≠ t₂) :
    (paddedBlock d₁ t₁ ∩ paddedBlock d₂ t₂).card =
      (mParam K V - 1) + (if d₂.rep t₁.val = 0 then 1 else 0) +
        (if d₁.rep t₂.val = 0 then 1 else 0) := by
  set K12 := puncturedKer d₁ ∩ puncturedKer d₂
  have hK12_card : K12.card = mParam K V - 1 := card_puncturedKer_inter_puncturedKer hne
  have ht1_not_K12 : t₁ ∉ K12 := by simp [K12, puncturedKer, ht₁]
  have ht2_not_K12 : t₂ ∉ K12 := by simp [K12, puncturedKer, ht₂]
  have hset : paddedBlock d₁ t₁ ∩ paddedBlock d₂ t₂ =
      (if d₂.rep t₁.val = 0 then {t₁} else ∅) ∪
      ((if d₁.rep t₂.val = 0 then {t₂} else ∅) ∪ K12) := by
    ext x
    simp only [paddedBlock, K12, puncturedKer, Finset.mem_inter, Finset.mem_insert,
      Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : d₂.rep t₁.val = 0 <;> by_cases h2 : d₁.rep t₂.val = 0
    · simp only [if_pos h1, if_pos h2, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hx1, rfl | hx2⟩
        · exact absurd rfl htne
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hx1, hx2⟩)
      · rintro (rfl | rfl | ⟨hx1, hx2⟩)
        · exact ⟨Or.inl rfl, Or.inr h1⟩
        · exact ⟨Or.inr h2, Or.inl rfl⟩
        · exact ⟨Or.inr hx1, Or.inr hx2⟩
    · simp only [if_pos h1, if_neg h2, Finset.mem_singleton, Finset.not_mem_empty, false_or]
      constructor
      · rintro ⟨rfl | hx1, rfl | hx2⟩
        · exact absurd rfl htne
        · exact Or.inl rfl
        · exact absurd hx1 h2
        · exact Or.inr ⟨hx1, hx2⟩
      · rintro (rfl | ⟨hx1, hx2⟩)
        · exact ⟨Or.inl rfl, Or.inr h1⟩
        · exact ⟨Or.inr hx1, Or.inr hx2⟩
    · simp only [if_neg h1, if_pos h2, Finset.mem_singleton, Finset.not_mem_empty, false_or]
      constructor
      · rintro ⟨rfl | hx1, rfl | hx2⟩
        · exact absurd rfl htne
        · exact absurd hx2 h1
        · exact Or.inl rfl
        · exact Or.inr ⟨hx1, hx2⟩
      · rintro (rfl | ⟨hx1, hx2⟩)
        · exact ⟨Or.inr h2, Or.inl rfl⟩
        · exact ⟨Or.inr hx1, Or.inr hx2⟩
    · simp only [if_neg h1, if_neg h2, Finset.not_mem_empty, false_or]
      constructor
      · rintro ⟨rfl | hx1, rfl | hx2⟩
        · exact absurd rfl htne
        · exact absurd hx2 h1
        · exact absurd hx1 h2
        · exact ⟨hx1, hx2⟩
      · rintro ⟨hx1, hx2⟩
        exact ⟨Or.inr hx1, Or.inr hx2⟩
  rw [hset]
  by_cases h1 : d₂.rep t₁.val = 0 <;> by_cases h2 : d₁.rep t₂.val = 0
  · simp only [if_pos h1, if_pos h2]
    have hd2 : Disjoint ({t₂} : Finset (Nonzero V)) K12 := by
      simp [ht2_not_K12]
    have hd1 : Disjoint ({t₁} : Finset (Nonzero V)) ({t₂} ∪ K12) := by
      simp [htne, htne.symm, ht1_not_K12]
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, hK12_card]
    simp; omega
  · simp only [if_pos h1, if_neg h2, Finset.empty_union]
    have hd1 : Disjoint ({t₁} : Finset (Nonzero V)) K12 := by simp [ht1_not_K12]
    simp [Finset.card_union_of_disjoint hd1, hK12_card]; omega
  · simp only [if_neg h1, if_pos h2, Finset.empty_union]
    have hd2 : Disjoint ({t₂} : Finset (Nonzero V)) K12 := by simp [ht2_not_K12]
    simp [Finset.card_union_of_disjoint hd2, hK12_card]; omega
  · simp only [if_neg h1, if_neg h2, Finset.empty_union, hK12_card, add_zero]

/-- Bounds `m - 1 ≤ |P_{d₁, t₁} ∩ P_{d₂, t₂}| ≤ m + 1` for all `d₁ ≠ d₂` and admissible refills. -/
lemma card_paddedBlock_inter_paddedBlock_bounds {d₁ d₂ : Direction K V} (hne : d₁ ≠ d₂)
    {t₁ t₂ : Nonzero V} (ht₁ : d₁.rep t₁.val ≠ 0) (ht₂ : d₂.rep t₂.val ≠ 0) :
    mParam K V - 1 ≤ (paddedBlock d₁ t₁ ∩ paddedBlock d₂ t₂).card ∧
    (paddedBlock d₁ t₁ ∩ paddedBlock d₂ t₂).card ≤ mParam K V + 1 := by
  by_cases hteq : t₁ = t₂
  · subst hteq
    have heq : paddedBlock d₁ t₁ ∩ paddedBlock d₂ t₁ =
        insert t₁ (puncturedKer d₁ ∩ puncturedKer d₂) := by
      ext x
      simp only [paddedBlock, Finset.mem_inter, Finset.mem_insert]
      tauto
    have hnot : t₁ ∉ puncturedKer d₁ ∩ puncturedKer d₂ := by
      simp [puncturedKer, ht₁]
    rw [heq, Finset.card_insert_of_not_mem hnot, card_puncturedKer_inter_puncturedKer hne]
    have hpos : 1 ≤ mParam K V := Nat.one_le_pow _ _ Fintype.card_pos
    omega
  · rw [card_paddedBlock_inter_paddedBlock_of_ne hne ht₁ ht₂ hteq]
    have hpos : 1 ≤ mParam K V := Nat.one_le_pow _ _ Fintype.card_pos
    split_ifs <;> omega

end TwoDirections

section ThreeDirections

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V] [DecidableEq V]

/-- The triple evaluation linear map `x ↦ ![d₁.rep x, d₂.rep x, d₃.rep x]`. -/
noncomputable def tripleEval (d₁ d₂ d₃ : Direction K V) : V →ₗ[K] (Fin 3 → K) :=
  LinearMap.pi ![d₁.rep, d₂.rep, d₃.rep]

lemma tripleEval_apply (d₁ d₂ d₃ : Direction K V) (x : V) :
    tripleEval d₁ d₂ d₃ x = ![d₁.rep x, d₂.rep x, d₃.rep x] := by
  ext i
  fin_cases i <;> rfl

/-- The rank `r = dim(range(d₁, d₂, d₃))` of three directions with `d₁ ≠ d₂` lies in `{2, 3}`. -/
lemma tripleEval_rank_eq_two_or_three {d₁ d₂ d₃ : Direction K V} (h12 : d₁ ≠ d₂) :
    Module.finrank K (LinearMap.range (tripleEval d₁ d₂ d₃)) = 2 ∨
    Module.finrank K (LinearMap.range (tripleEval d₁ d₂ d₃)) = 3 := by
  have hle3 : Module.finrank K (LinearMap.range (tripleEval d₁ d₂ d₃)) ≤ 3 := by
    calc Module.finrank K (LinearMap.range (tripleEval d₁ d₂ d₃))
        ≤ Module.finrank K (Fin 3 → K) := Submodule.finrank_le _
      _ = 3 := by simp
  -- Project Fin 3 → K onto K × K via (v 0, v 1)
  let proj : (Fin 3 → K) →ₗ[K] K × K :=
    LinearMap.prod (LinearMap.proj (0 : Fin 3)) (LinearMap.proj (1 : Fin 3))
  have hcomp : proj.comp (tripleEval d₁ d₂ d₃) = d₁.rep.prod d₂.rep := by
    ext x <;> rfl
  have hsurj : Function.Surjective (proj.comp (LinearMap.range (tripleEval d₁ d₂ d₃)).subtype) := by
    intro y
    obtain ⟨x, hx⟩ := pairEval_surjective h12 y
    refine ⟨⟨tripleEval d₁ d₂ d₃ x, x, rfl⟩, ?_⟩
    have : proj (tripleEval d₁ d₂ d₃ x) = (d₁.rep.prod d₂.rep) x :=
      congrFun (congrArg DFunLike.coe hcomp) x
    simpa [this] using hx
  have hge2 : 2 ≤ Module.finrank K (LinearMap.range (tripleEval d₁ d₂ d₃)) := by
    let g := proj.comp (LinearMap.range (tripleEval d₁ d₂ d₃)).subtype
    have hrg : LinearMap.range g = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hrk := LinearMap.finrank_range_add_finrank_ker g
    rw [hrg, finrank_top] at hrk
    have hdim : Module.finrank K (K × K) = 2 := by
      simp [Module.finrank_prod, Module.finrank_self]
    omega
  omega

/-- Cardinality of `(ker d₁ ∩ ker d₂ ∩ ker d₃) \ {0}` is `q^(d - r) - 1`. -/
lemma card_triple_puncturedKer (d₁ d₂ d₃ : Direction K V) :
    (puncturedKer d₁ ∩ puncturedKer d₂ ∩ puncturedKer d₃).card =
      (Fintype.card K) ^
        (Module.finrank K V - Module.finrank K (LinearMap.range (tripleEval d₁ d₂ d₃))) - 1 := by
  have hfilter : puncturedKer d₁ ∩ puncturedKer d₂ ∩ puncturedKer d₃ =
      Finset.univ.filter (fun x : Nonzero V => tripleEval d₁ d₂ d₃ x.val = 0) := by
    ext x
    simp only [puncturedKer, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      tripleEval_apply]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      ext i; fin_cases i <;> simp [h1, h2, h3]
    · intro h
      exact ⟨⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩,
        by simpa using congrFun h 2⟩
  rw [hfilter, card_nonzero_filter_eq_sub_one_of_zero (fun x => tripleEval d₁ d₂ d₃ x = 0) (by simp)]
  have h0mem : (0 : Fin 3 → K) ∈ LinearMap.range (tripleEval d₁ d₂ d₃) := ⟨0, map_zero _⟩
  rw [card_filter_linearMap_eq_pow (tripleEval d₁ d₂ d₃) h0mem]

/-- Cardinality of three intact hyperplanes `H_{d₁,a} ∩ H_{d₂,b} ∩ H_{d₃,c}` is `0` or `q^(d - r)`. -/
lemma card_triple_intactBlock_eq_zero_or_pow (d₁ d₂ d₃ : Direction K V) (a b c : Kˣ) :
    (intactBlock d₁ a ∩ intactBlock d₂ b ∩ intactBlock d₃ c).card = 0 ∨
    (intactBlock d₁ a ∩ intactBlock d₂ b ∩ intactBlock d₃ c).card =
      (Fintype.card K) ^
        (Module.finrank K V - Module.finrank K (LinearMap.range (tripleEval d₁ d₂ d₃))) := by
  have hfilter : intactBlock d₁ a ∩ intactBlock d₂ b ∩ intactBlock d₃ c =
      Finset.univ.filter (fun x : Nonzero V => tripleEval d₁ d₂ d₃ x.val = ![(a : K), (b : K), (c : K)]) := by
    ext x
    simp only [intactBlock, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      tripleEval_apply]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      ext i; fin_cases i <;> simp [h1, h2, h3]
    · intro h
      exact ⟨⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩,
        by simpa using congrFun h 2⟩
  have h0not : ¬ (tripleEval d₁ d₂ d₃ 0 = ![(a : K), (b : K), (c : K)]) := by
    intro h
    have h0 := congrFun h 0
    simp at h0
    exact a.ne_zero h0.symm
  rw [hfilter, card_nonzero_filter_eq_of_not_zero
    (fun x => tripleEval d₁ d₂ d₃ x = ![(a : K), (b : K), (c : K)]) h0not]
  by_cases hmem : ![(a : K), (b : K), (c : K)] ∈ LinearMap.range (tripleEval d₁ d₂ d₃)
  · exact Or.inr (card_filter_linearMap_eq_pow (tripleEval d₁ d₂ d₃) hmem)
  · exact Or.inl (card_filter_linearMap_eq_zero_of_not_mem_range (tripleEval d₁ d₂ d₃) hmem)

/-- When `rank(d₁, d₂, d₃) = 3`, every triple of intact hyperplanes intersects in `q^(d - 3)` points. -/
lemma card_triple_intactBlock_of_rank_three {d₁ d₂ d₃ : Direction K V}
    (hr : Module.finrank K (LinearMap.range (tripleEval d₁ d₂ d₃)) = 3) (a b c : Kˣ) :
    (intactBlock d₁ a ∩ intactBlock d₂ b ∩ intactBlock d₃ c).card =
      (Fintype.card K) ^ (Module.finrank K V - 3) := by
  have htop : LinearMap.range (tripleEval d₁ d₂ d₃) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hr]; simp)
  have hsurj : Function.Surjective (tripleEval d₁ d₂ d₃) := LinearMap.range_eq_top.mp htop
  have hfilter : intactBlock d₁ a ∩ intactBlock d₂ b ∩ intactBlock d₃ c =
      Finset.univ.filter (fun x : Nonzero V => tripleEval d₁ d₂ d₃ x.val = ![(a : K), (b : K), (c : K)]) := by
    ext x
    simp only [intactBlock, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      tripleEval_apply]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      ext i; fin_cases i <;> simp [h1, h2, h3]
    · intro h
      exact ⟨⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩,
        by simpa using congrFun h 2⟩
  have h0not : ¬ (tripleEval d₁ d₂ d₃ 0 = ![(a : K), (b : K), (c : K)]) := by
    intro h
    have h0 := congrFun h 0
    simp at h0
    exact a.ne_zero h0.symm
  rw [hfilter, card_nonzero_filter_eq_of_not_zero
    (fun x => tripleEval d₁ d₂ d₃ x = ![(a : K), (b : K), (c : K)]) h0not]
  have h := card_filter_linearMap_eq_of_surjective (tripleEval d₁ d₂ d₃) hsurj ![(a : K), (b : K), (c : K)]
  simpa using h

end ThreeDirections

end AffineRigidity
