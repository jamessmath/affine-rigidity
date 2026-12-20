import AffineRigidity.Detection
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option linter.unusedSectionVars false

/-!
# Theorem 3.4 — Universal Flip Hierarchy (`Affine_Rigidity_v2_1.pdf`)

Formalizes all four parts of Theorem 3.4 in the full admissible regime
`(q ≥ 3 ∧ d ≥ 3) ∨ (q = 2 ∧ d ≥ 4)`:
1. Strict nesting of detection supports `A(r₁) ⊋ A(r₂) ⊋ ⋯ ⊋ A(rₖ) ⊋ ∅`, unique
   ordering `(r₁, ..., rₖ)` of `R = {t_f : f ∈ S}`, linear independence of `r₁, ..., rₖ`
   in every characteristic, and `k ≤ d`.
2. Partition of `D_A` into `k + 1` types (Type `0` unflipped with `f(r_i) = 0`;
   Type `j` (`1 ≤ j ≤ k`) flipped with `(f(r₁),...,f(rₖ)) = u(1^j, 0^{k-j})` and
   uniquely forced refill `t_f = r_j`, each positive type nonempty).
3. Sharp upper bound `n ≤ n_k(d, q) = k * q^(d - k) + N_{d-k}(q)` and strict
   monotonicity `n_k(d, q) - n_{k+1}(d, q) = k * (q - 1) * q^(d - k - 1) > 0`
   for `1 ≤ k < d`.
4. Converse shifted `(k + 1)`-cycle isomorphism `C_{r₁,...,rₖ}` realizing precisely
   the positive-type flips (and suffix cycles `C_{r_j,...,rₖ}`), and unique factorization
   `Φ = Ψ ∘ C_{r₁,...,rₖ}` with `Ψ` unflipped.
-/

namespace AffineRigidity

open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V] [DecidableEq V]

section ArithMonotonicity

/-- Exact identity `N_j(q) = q^(j-1) + N_{j-1}(q)` for `q ≥ 2` and `j ≥ 1`. -/
lemma Nproj_succ {q : ℕ} (hq : 2 ≤ q) (j : ℕ) :
    Nproj q (j + 1) = q ^ j + Nproj q j := by
  unfold Nproj
  have hq1 : 0 < q - 1 := by omega
  have hdvd : (q - 1) ∣ (q ^ j - 1) := by
    induction j with
    | zero => simp
    | succ m ih =>
      rcases ih with ⟨t, ht⟩
      refine ⟨q ^ m + t, ?_⟩
      have hpow : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
      have hq_eq : q = (q - 1) + 1 := by omega
      calc q ^ (m + 1) - 1
          = q * q ^ m - 1 := by rw [pow_succ']
        _ = ((q - 1) + 1) * q ^ m - 1 := by rw [← hq_eq]
        _ = (q - 1) * q ^ m + (q ^ m - 1) := by rw [add_mul, one_mul]; omega
        _ = (q - 1) * q ^ m + (q - 1) * t := by rw [ht]
        _ = (q - 1) * (q ^ m + t) := by ring
  rcases hdvd with ⟨t, ht⟩
  have hpow : 1 ≤ q ^ j := Nat.one_le_pow j q (by omega)
  have h1 : q ^ (j + 1) - 1 = (q - 1) * (q ^ j + t) := by
    have hq_eq : q = (q - 1) + 1 := by omega
    calc q ^ (j + 1) - 1
        = q * q ^ j - 1 := by rw [pow_succ']
      _ = ((q - 1) + 1) * q ^ j - 1 := by rw [← hq_eq]
      _ = (q - 1) * q ^ j + (q ^ j - 1) := by
            rw [add_mul, one_mul]
            omega
      _ = (q - 1) * q ^ j + (q - 1) * t := by rw [ht]
      _ = (q - 1) * (q ^ j + t) := by ring
  rw [h1, ht, Nat.mul_div_cancel_left _ hq1, Nat.mul_div_cancel_left _ hq1]

/-- **Theorem 3.4 (Part 3, Monotonicity)**: For `q ≥ 2` and `1 ≤ k < d`,
    `n_k(d, q) - n_{k+1}(d, q) = k * (q - 1) * q^(d - k - 1)` and `n_{k+1}(d, q) < n_k(d, q)`. -/
theorem nBound_sub_succ {d q k : ℕ} (hq : 2 ≤ q) (hkd : k < d) :
    nBound d q k - nBound d q (k + 1) = k * (q - 1) * q ^ (d - k - 1) := by
  unfold nBound
  have hdk1 : d - (k + 1) = d - k - 1 := by omega
  have hsub : d - k = (d - k - 1) + 1 := by omega
  rw [hdk1]
  conv_lhs =>
    arg 1
    rw [hsub, Nproj_succ hq, pow_succ']
  have hq_eq : q = (q - 1) + 1 := by omega
  have hcalc : k * (q * q ^ (d - k - 1)) + (q ^ (d - k - 1) + Nproj q (d - k - 1)) =
      ((k + 1) * q ^ (d - k - 1) + Nproj q (d - k - 1)) + k * (q - 1) * q ^ (d - k - 1) := by
    calc k * (q * q ^ (d - k - 1)) + (q ^ (d - k - 1) + Nproj q (d - k - 1))
        = k * (((q - 1) + 1) * q ^ (d - k - 1)) + q ^ (d - k - 1) + Nproj q (d - k - 1) := by
            rw [← hq_eq]; ring
      _ = ((k + 1) * q ^ (d - k - 1) + Nproj q (d - k - 1)) + k * (q - 1) * q ^ (d - k - 1) := by
            ring
  rw [hcalc, Nat.add_sub_cancel_left]

theorem nBound_strictAnti {d q k : ℕ} (hq : 2 ≤ q) (hk1 : 1 ≤ k) (hkd : k < d) :
    nBound d q (k + 1) < nBound d q k := by
  have hsub := nBound_sub_succ hq hkd
  have hpos : 0 < k * (q - 1) * q ^ (d - k - 1) := by
    have h1 : 0 < k := by omega
    have h2 : 0 < q - 1 := by omega
    have h3 : 0 < q ^ (d - k - 1) := pow_pos (by omega) _
    positivity
  omega

theorem nBound_antitone {d q k₁ k₂ : ℕ} (hq : 2 ≤ q) (hk1 : 1 ≤ k₁) (hle : k₁ ≤ k₂) (hk2 : k₂ ≤ d) :
    nBound d q k₂ ≤ nBound d q k₁ := by
  induction k₂, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have hlt : nBound d q (m + 1) < nBound d q m :=
      nBound_strictAnti hq (by omega) (by omega)
    have ihm := ih (by omega)
    omega

end ArithMonotonicity

section StrictNestingAndTyping

variable {A B : Presentation K V}

/-- Every pair of distinct flipped refills has strictly nested detection supports. -/
lemma flippedRefills_strict_comparable (Φ : BlockIso A B) (hAdm : Admissible K V)
    {a b : Nonzero V} (ha : a ∈ Φ.flippedRefills) (hb : b ∈ Φ.flippedRefills) (hne : a ≠ b) :
    A.detectionSupport a ⊂ A.detectionSupport b ∨ A.detectionSupport b ⊂ A.detectionSupport a := by
  rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨j, hj, rfl⟩
  simp only [BlockIso.flippedDirs, Finset.mem_filter] at hi hj
  rcases pair_obstruction_dichotomy Φ hAdm hi.1 hj.1 hi.2 hj.2 hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (detectionSupport_ssubset Φ hAdm hi.1 hj.1 hi.2 hj.2 hne h1 h2)
  · exact Or.inr (detectionSupport_ssubset Φ hAdm hj.1 hi.1 hj.2 hi.2 hne.symm h2 h1)

/-- Cardinality of `A(a)` is injective on `Φ.flippedRefills`. -/
lemma card_detectionSupport_injOn_flippedRefills (Φ : BlockIso A B) (hAdm : Admissible K V) :
    Set.InjOn (fun a => (A.detectionSupport a).card) (Φ.flippedRefills : Set (Nonzero V)) := by
  intro a ha b hb hcard
  dsimp only at hcard
  by_contra hne
  rcases flippedRefills_strict_comparable Φ hAdm ha hb hne with hlt | hlt
  · have := Finset.card_lt_card hlt; omega
  · have := Finset.card_lt_card hlt; omega

/-- Canonical ordering `(r₁, ..., rₖ)` of `Φ.flippedRefills` by strictly decreasing
    detection supports `A(r₁) ⊋ A(r₂) ⊋ ⋯ ⊋ A(rₖ)`. -/
noncomputable def BlockIso.orderedRefills (Φ : BlockIso A B) (hAdm : Admissible K V) :
    List (Nonzero V) :=
  let RSub := {a : Nonzero V // a ∈ Φ.flippedRefills}
  let rel : RSub → RSub → Prop :=
    fun x y => (A.detectionSupport y.val).card ≤ (A.detectionSupport x.val).card
  haveI : IsTrans RSub rel := ⟨fun _ _ _ h1 h2 => le_trans h2 h1⟩
  haveI : IsTotal RSub rel := ⟨fun _ _ => le_total _ _⟩
  haveI : IsAntisymm RSub rel := ⟨fun x y hxy hyx =>
    Subtype.ext (card_detectionSupport_injOn_flippedRefills Φ hAdm x.property y.property
      (le_antisymm hyx hxy))⟩
  ((Finset.univ : Finset RSub).sort rel).map Subtype.val

lemma BlockIso.orderedRefills_length (Φ : BlockIso A B) (hAdm : Admissible K V) :
    (Φ.orderedRefills hAdm).length = Φ.flippedRefills.card := by
  unfold BlockIso.orderedRefills
  rw [List.length_map, Finset.length_sort, Finset.card_univ, Fintype.card_coe]

lemma BlockIso.mem_orderedRefills_iff (Φ : BlockIso A B) (hAdm : Admissible K V)
    (a : Nonzero V) :
    a ∈ Φ.orderedRefills hAdm ↔ a ∈ Φ.flippedRefills := by
  unfold BlockIso.orderedRefills
  simp only [List.mem_map, Finset.mem_sort, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨x, hx⟩, rfl⟩; exact hx
  · intro ha; exact ⟨⟨a, ha⟩, rfl⟩

lemma BlockIso.orderedRefills_nodup (Φ : BlockIso A B) (hAdm : Admissible K V) :
    (Φ.orderedRefills hAdm).Nodup := by
  unfold BlockIso.orderedRefills
  set RSub := {a : Nonzero V // a ∈ Φ.flippedRefills}
  set rel : RSub → RSub → Prop :=
    fun x y => (A.detectionSupport y.val).card ≤ (A.detectionSupport x.val).card
  haveI : IsTrans RSub rel := ⟨fun _ _ _ h1 h2 => le_trans h2 h1⟩
  haveI : IsTotal RSub rel := ⟨fun _ _ => le_total _ _⟩
  haveI : IsAntisymm RSub rel := ⟨fun x y hxy hyx =>
    Subtype.ext (card_detectionSupport_injOn_flippedRefills Φ hAdm x.property y.property
      (le_antisymm hyx hxy))⟩
  exact (Finset.sort_nodup rel (Finset.univ : Finset RSub)).map Subtype.val_injective

/-- **Theorem 3.4 (Part 1a — Strict Nesting)**: For `i < j < k`,
    `A(r_j) ⊊ A(r_i)` and every `A(r_i)` is nonempty. -/
theorem BlockIso.orderedRefills_ssubset (Φ : BlockIso A B) (hAdm : Admissible K V)
    {i j : ℕ} (hi : i < (Φ.orderedRefills hAdm).length) (hj : j < (Φ.orderedRefills hAdm).length)
    (hij : i < j) :
    A.detectionSupport ((Φ.orderedRefills hAdm)[j]) ⊂
      A.detectionSupport ((Φ.orderedRefills hAdm)[i]) := by
  have hmem_i : (Φ.orderedRefills hAdm)[i] ∈ Φ.flippedRefills :=
    (Φ.mem_orderedRefills_iff hAdm _).mp (List.getElem_mem hi)
  have hmem_j : (Φ.orderedRefills hAdm)[j] ∈ Φ.flippedRefills :=
    (Φ.mem_orderedRefills_iff hAdm _).mp (List.getElem_mem hj)
  have hne : (Φ.orderedRefills hAdm)[i] ≠ (Φ.orderedRefills hAdm)[j] := by
    intro heq
    have := (List.nodup_iff_injective_getElem.mp (Φ.orderedRefills_nodup hAdm))
      (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
    simp at this
    omega
  have hcard_le : (A.detectionSupport ((Φ.orderedRefills hAdm)[j])).card ≤
      (A.detectionSupport ((Φ.orderedRefills hAdm)[i])).card := by
    unfold BlockIso.orderedRefills at hi hj ⊢
    set RSub := {a : Nonzero V // a ∈ Φ.flippedRefills}
    set rel : RSub → RSub → Prop :=
      fun x y => (A.detectionSupport y.val).card ≤ (A.detectionSupport x.val).card
    haveI : IsTrans RSub rel := ⟨fun _ _ _ h1 h2 => le_trans h2 h1⟩
    haveI : IsTotal RSub rel := ⟨fun _ _ => le_total _ _⟩
    haveI : IsAntisymm RSub rel := ⟨fun x y hxy hyx =>
      Subtype.ext (card_detectionSupport_injOn_flippedRefills Φ hAdm x.property y.property
        (le_antisymm hyx hxy))⟩
    have hsorted := Finset.sort_sorted rel (Finset.univ : Finset RSub)
    have hlen_sort : ((Finset.univ : Finset RSub).sort rel).length =
        (((Finset.univ : Finset RSub).sort rel).map Subtype.val).length := (List.length_map _).symm
    have hi' : i < ((Finset.univ : Finset RSub).sort rel).length := by rw [hlen_sort]; exact hi
    have hj' : j < ((Finset.univ : Finset RSub).sort rel).length := by rw [hlen_sort]; exact hj
    have hrel := List.pairwise_iff_getElem.mp hsorted i j hi' hj' hij
    simpa [rel] using hrel
  rcases flippedRefills_strict_comparable Φ hAdm hmem_i hmem_j hne with hlt | hlt
  · exfalso
    have := Finset.card_lt_card hlt
    omega
  · exact hlt

lemma BlockIso.orderedRefills_detectionSupport_nonempty (Φ : BlockIso A B) (hAdm : Admissible K V)
    {i : ℕ} (hi : i < (Φ.orderedRefills hAdm).length) :
    (A.detectionSupport ((Φ.orderedRefills hAdm)[i])).Nonempty := by
  have hmem : (Φ.orderedRefills hAdm)[i] ∈ Φ.flippedRefills :=
    (Φ.mem_orderedRefills_iff hAdm _).mp (List.getElem_mem hi)
  rcases Finset.mem_image.mp hmem with ⟨f, hf, hfeq⟩
  simp only [BlockIso.flippedDirs, Finset.mem_filter] at hf
  refine ⟨f, ?_⟩
  simp only [Presentation.detectionSupport, Finset.mem_filter]
  exact ⟨hf.1, hfeq ▸ A.refill_admissible f hf.1⟩

/-- **Theorem 3.4 (Part 1b — Uniqueness of Ordering)**: Any list `rs'` of the elements of
    `Φ.flippedRefills` with strictly decreasing detection supports must equal `Φ.orderedRefills hAdm`. -/
theorem BlockIso.orderedRefills_unique (Φ : BlockIso A B) (hAdm : Admissible K V)
    (rs' : List (Nonzero V))
    (hlen : rs'.length = Φ.flippedRefills.card)
    (hmem : ∀ x, x ∈ rs' ↔ x ∈ Φ.flippedRefills)
    (hnest : ∀ (i j : ℕ) (hi : i < rs'.length) (hj : j < rs'.length),
      i < j → A.detectionSupport (rs'[j]) ⊂ A.detectionSupport (rs'[i])) :
    rs' = Φ.orderedRefills hAdm := by
  set rs := Φ.orderedRefills hAdm
  have hlen_eq : rs'.length = rs.length := hlen.trans (Φ.orderedRefills_length hAdm).symm
  -- Two lists of the same length over the same Finset, both strictly decreasing in card A(·), are equal
  have hcard_dec : ∀ (i j : ℕ) (hi : i < rs'.length) (hj : j < rs'.length),
      i < j → (A.detectionSupport (rs'[j])).card < (A.detectionSupport (rs'[i])).card :=
    fun i j hi hj hij => Finset.card_lt_card (hnest i j hi hj hij)
  have hcard_dec_rs : ∀ (i j : ℕ) (hi : i < rs.length) (hj : j < rs.length),
      i < j → (A.detectionSupport (rs[j])).card < (A.detectionSupport (rs[i])).card :=
    fun i j hi hj hij => Finset.card_lt_card (Φ.orderedRefills_ssubset hAdm hi hj hij)
  apply List.ext_getElem hlen_eq
  intro idx h1 h2
  -- Show both rs'[idx] and rs[idx] have the same number of elements in R with strictly larger support
  have hcount : ∀ (l : List (Nonzero V)) (hl : ∀ x, x ∈ l ↔ x ∈ Φ.flippedRefills)
      (hdec : ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
        i < j → (A.detectionSupport (l[j])).card < (A.detectionSupport (l[i])).card)
      (k : ℕ) (hk : k < l.length),
      (Φ.flippedRefills.filter (fun x => (A.detectionSupport (l[k])).card < (A.detectionSupport x).card)).card = k := by
    intro l hl hdec k hk
    have hnd : l.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro a b hab
      dsimp only at hab
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have := hdec a.val b.val a.isLt b.isLt hlt; rw [hab] at this; omega
      · have := hdec b.val a.val b.isLt a.isLt hlt; rw [hab] at this; omega
    have hbij : (Φ.flippedRefills.filter (fun x =>
        (A.detectionSupport (l[k])).card < (A.detectionSupport x).card)).card =
        (Finset.range k).card := by
      symm
      refine Finset.card_bij (fun i (hi : i ∈ Finset.range k) => l[i]'(by
        have := Finset.mem_range.mp hi; omega)) ?_ ?_ ?_
      · intro i hi
        have hik : i < k := Finset.mem_range.mp hi
        simp only [Finset.mem_filter]
        exact ⟨(hl _).mp (List.getElem_mem (by omega)), hdec i k (by omega) hk hik⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1' : i₁ < l.length := by have := Finset.mem_range.mp hi₁; omega
        have h2' : i₂ < l.length := by have := Finset.mem_range.mp hi₂; omega
        have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i₁, h1'⟩) (a₂ := ⟨i₂, h2'⟩) heq
        simpa using this
      · intro x hx
        simp only [Finset.mem_filter] at hx
        rcases List.getElem_of_mem ((hl x).mpr hx.1) with ⟨i, hi, rfl⟩
        have hik : i < k := by
          refine Classical.byContradiction fun hge => ?_
          push_neg at hge
          rcases eq_or_lt_of_le hge with rfl | hlt
          · omega
          · have := hdec k i hk hi hlt; omega
        exact ⟨i, Finset.mem_range.mpr hik, rfl⟩
    simpa using hbij
  have hc1 := hcount rs' hmem hcard_dec idx h1
  have hc2 := hcount rs (Φ.mem_orderedRefills_iff hAdm) hcard_dec_rs idx h2
  have hcard_eq : (A.detectionSupport (rs'[idx])).card = (A.detectionSupport (rs[idx])).card := by
    refine Classical.byContradiction fun hne => ?_
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hsub : Φ.flippedRefills.filter (fun x => (A.detectionSupport (rs[idx])).card < (A.detectionSupport x).card) ⊂
          Φ.flippedRefills.filter (fun x => (A.detectionSupport (rs'[idx])).card < (A.detectionSupport x).card) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => by simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩, ?_⟩
        intro heq
        have hmem_rs : rs[idx] ∈ Φ.flippedRefills.filter (fun x => (A.detectionSupport (rs'[idx])).card < (A.detectionSupport x).card) := by
          simp only [Finset.mem_filter]
          exact ⟨(Φ.mem_orderedRefills_iff hAdm _).mp (List.getElem_mem h2), hlt⟩
        rw [← heq] at hmem_rs
        simp at hmem_rs
      have := Finset.card_lt_card hsub
      omega
    · have hsub : Φ.flippedRefills.filter (fun x => (A.detectionSupport (rs'[idx])).card < (A.detectionSupport x).card) ⊂
          Φ.flippedRefills.filter (fun x => (A.detectionSupport (rs[idx])).card < (A.detectionSupport x).card) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => by simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩, ?_⟩
        intro heq
        have hmem_rs' : rs'[idx] ∈ Φ.flippedRefills.filter (fun x => (A.detectionSupport (rs[idx])).card < (A.detectionSupport x).card) := by
          simp only [Finset.mem_filter]
          exact ⟨(hmem _).mp (List.getElem_mem h1), hlt⟩
        rw [← heq] at hmem_rs'
        simp at hmem_rs'
      have := Finset.card_lt_card hsub
      omega
  exact card_detectionSupport_injOn_flippedRefills Φ hAdm
    ((hmem _).mp (List.getElem_mem h1))
    ((Φ.mem_orderedRefills_iff hAdm _).mp (List.getElem_mem h2))
    hcard_eq

/-- Key triangularity lemma: if `f ∈ S` has `A.refill f = rs[j]` and `j < ℓ`, then `f(rs[ℓ]) = 0`. -/
lemma BlockIso.refill_eval_eq_zero_of_lt (Φ : BlockIso A B) (hAdm : Admissible K V)
    {f : Direction K V} (hf : f ∈ A.dirs) (hfl : Φ.isFlipped f)
    {j ℓ : ℕ} (hj : j < (Φ.orderedRefills hAdm).length) (hℓ : ℓ < (Φ.orderedRefills hAdm).length)
    (hjℓ : j < ℓ) (hrf : A.refill f = (Φ.orderedRefills hAdm)[j]) :
    f.rep ((Φ.orderedRefills hAdm)[ℓ]).val = 0 := by
  have hmem_ℓ : (Φ.orderedRefills hAdm)[ℓ] ∈ Φ.flippedRefills :=
    (Φ.mem_orderedRefills_iff hAdm _).mp (List.getElem_mem hℓ)
  rcases Finset.mem_image.mp hmem_ℓ with ⟨g, hg, hgeq⟩
  simp only [BlockIso.flippedDirs, Finset.mem_filter] at hg
  have hnest := Φ.orderedRefills_ssubset hAdm hj hℓ hjℓ
  have hg_in_ℓ : g ∈ A.detectionSupport ((Φ.orderedRefills hAdm)[ℓ]) := by
    simp [Presentation.detectionSupport, hg.1, hgeq ▸ A.refill_admissible g hg.1]
  have hg_in_j : g ∈ A.detectionSupport ((Φ.orderedRefills hAdm)[j]) := hnest.1 hg_in_ℓ
  simp only [Presentation.detectionSupport, Finset.mem_filter] at hg_in_j
  have hne : A.refill f ≠ A.refill g := by
    rw [hrf, hgeq]
    intro heq
    have := (List.nodup_iff_injective_getElem.mp (Φ.orderedRefills_nodup hAdm))
      (a₁ := ⟨j, hj⟩) (a₂ := ⟨ℓ, hℓ⟩) heq
    simp at this
    omega
  have hp := pair_obstruction_eq Φ hAdm hf hg.1 hfl hg.2 hne
  rw [hrf, hgeq] at hp
  rw [if_neg hg_in_j.2] at hp
  by_contra hne0
  rw [if_neg hne0] at hp
  omega

/-- **Theorem 3.4 (Part 1c — Linear Independence and `k ≤ d`)**:
    The ordered flipped refills `r₁, ..., rₖ` are linearly independent over `K`
    in every characteristic; hence `k ≤ dim_K V`. -/
theorem BlockIso.orderedRefills_linearIndependent (Φ : BlockIso A B) (hAdm : Admissible K V) :
    LinearIndependent K (fun i : Fin (Φ.orderedRefills hAdm).length =>
      ((Φ.orderedRefills hAdm)[i.val]).val) := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  by_contra hne
  push_neg at hne
  let supp : Finset (Fin (Φ.orderedRefills hAdm).length) :=
    Finset.univ.filter (fun i => c i ≠ 0)
  have hsupp_ne : supp.Nonempty := by
    rcases hne with ⟨i, hi⟩
    exact ⟨i, by simp [supp, hi]⟩
  let j := supp.min' hsupp_ne
  have hj_mem : j ∈ supp := Finset.min'_mem supp hsupp_ne
  have hcj : c j ≠ 0 := (Finset.mem_filter.mp hj_mem).2
  -- Pick witness f ∈ S with A.refill f = rs[j]
  have hmem_j : (Φ.orderedRefills hAdm)[j.val] ∈ Φ.flippedRefills :=
    (Φ.mem_orderedRefills_iff hAdm _).mp (List.getElem_mem j.isLt)
  rcases Finset.mem_image.mp hmem_j with ⟨f, hf, hfeq⟩
  simp only [BlockIso.flippedDirs, Finset.mem_filter] at hf
  have hfj_ne : f.rep ((Φ.orderedRefills hAdm)[j.val]).val ≠ 0 :=
    hfeq ▸ A.refill_admissible f hf.1
  -- Apply f.rep to ∑ i, c i • rs[i] = 0
  have h0 : f.rep (∑ i : Fin (Φ.orderedRefills hAdm).length,
      c i • ((Φ.orderedRefills hAdm)[i.val]).val) = 0 := by
    rw [hsum, map_zero]
  rw [map_sum] at h0
  have hterm : ∀ i : Fin (Φ.orderedRefills hAdm).length, i ≠ j →
      f.rep (c i • ((Φ.orderedRefills hAdm)[i.val]).val) = 0 := by
    intro i hij
    rw [map_smul, smul_eq_mul]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hci0 : c i = 0 := by
        by_contra hci
        have hi_mem : i ∈ supp := by simp [supp, hci]
        have hle : j ≤ i := Finset.min'_le supp i hi_mem
        exact not_le_of_gt hlt hle
      rw [hci0, zero_mul]
    · have hf0 : f.rep ((Φ.orderedRefills hAdm)[i.val]).val = 0 :=
        Φ.refill_eval_eq_zero_of_lt hAdm hf.1 hf.2 j.isLt i.isLt hgt hfeq
      rw [hf0, mul_zero]
  rw [Finset.sum_eq_single j (fun i _ hij => hterm i hij) (fun h => absurd (Finset.mem_univ j) h)] at h0
  rw [map_smul, smul_eq_mul] at h0
  rcases mul_eq_zero.mp h0 with hcj0 | hfj0
  · exact hcj hcj0
  · exact hfj_ne hfj0

theorem BlockIso.card_flippedRefills_le_dim (Φ : BlockIso A B) (hAdm : Admissible K V) :
    Φ.flippedRefills.card ≤ Module.finrank K V := by
  have hli := Φ.orderedRefills_linearIndependent hAdm
  have h := hli.fintype_card_le_finrank
  simpa [Φ.orderedRefills_length hAdm] using h

/-- Type index of a direction `f ∈ A.dirs`: the number of flipped refills detected by `f`. -/
noncomputable def BlockIso.dirType (Φ : BlockIso A B) (hAdm : Admissible K V)
    (f : Direction K V) : ℕ :=
  (Finset.univ.filter (fun i : Fin (Φ.orderedRefills hAdm).length =>
    f.rep ((Φ.orderedRefills hAdm)[i.val]).val ≠ 0)).card

/-- **Theorem 3.4 (Part 2 — Type Classification & Forced Refills)**:
    Every `f ∈ A.dirs` has a unique type `t = Φ.dirType hAdm f ∈ {0, ..., k}`:
    * `f(r_i) ≠ 0` iff `i < t`.
    * If `t = 0`: `f` is unflipped (`¬ Φ.isFlipped f`).
    * If `1 ≤ t ≤ k`: `f` is flipped (`Φ.isFlipped f`), `A.refill f = r_{t-1}`, and
      `f(r_i) = f(r_0) ≠ 0` for all `i < t` (with `f(r_i) = 0` for all `i ≥ t`). -/
theorem BlockIso.dirType_le (Φ : BlockIso A B) (hAdm : Admissible K V) (f : Direction K V) :
    Φ.dirType hAdm f ≤ (Φ.orderedRefills hAdm).length := by
  unfold BlockIso.dirType
  calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin (Φ.orderedRefills hAdm).length)).card :=
        Finset.card_filter_le _ _
    _ = (Φ.orderedRefills hAdm).length := by simp

theorem BlockIso.dirType_eval_ne_zero_iff (Φ : BlockIso A B) (hAdm : Admissible K V)
    {f : Direction K V} (hf : f ∈ A.dirs) (i : Fin (Φ.orderedRefills hAdm).length) :
    f.rep ((Φ.orderedRefills hAdm)[i.val]).val ≠ 0 ↔ i.val < Φ.dirType hAdm f := by
  let k := (Φ.orderedRefills hAdm).length
  let S_f : Finset (Fin k) := Finset.univ.filter (fun j : Fin k =>
    f.rep ((Φ.orderedRefills hAdm)[j.val]).val ≠ 0)
  -- S_f is downward closed because A(r_b) ⊂ A(r_a) for a < b
  have hdown : ∀ (a b : Fin k), a ≤ b → b ∈ S_f → a ∈ S_f := by
    intro a b hab hb
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact hb
    · simp only [S_f, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      have hnest := Φ.orderedRefills_ssubset hAdm a.isLt b.isLt hlt
      have hfb : f ∈ A.detectionSupport ((Φ.orderedRefills hAdm)[b.val]) := by
        simp [Presentation.detectionSupport, hf, hb]
      exact (Finset.mem_filter.mp (hnest.1 hfb)).2
  -- Downward-closed subset of Fin k equals {j | j.val < S_f.card}
  have hS_eq : S_f = Finset.univ.filter (fun j : Fin k => j.val < S_f.card) := by
    by_contra hne
    -- Show every j < S_f.card is in S_f; else S_f ⊆ {x | x < j}, card ≤ j < S_f.card
    have hsub1 : Finset.univ.filter (fun j : Fin k => j.val < S_f.card) ⊆ S_f := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_contra hj_not
      have hle : S_f ⊆ Finset.univ.filter (fun x : Fin k => x.val < j.val) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        push_neg at hge
        exact hj_not (hdown j x hge hx)
      have hcard_le : S_f.card ≤ (Finset.univ.filter (fun x : Fin k => x.val < j.val)).card :=
        Finset.card_le_card hle
      have hcard_lt : (Finset.univ.filter (fun x : Fin k => x.val < j.val)).card = j.val := by
        have hbij : (Finset.univ.filter (fun x : Fin k => x.val < j.val)).card = (Finset.range j.val).card := by
          refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
          · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
          · intro x₁ _ x₂ _ h; exact Fin.ext h
          · intro n hn
            have hnj := Finset.mem_range.mp hn
            exact ⟨⟨n, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hnj, rfl⟩
        simpa using hbij
      omega
    have hcard_eq : (Finset.univ.filter (fun j : Fin k => j.val < S_f.card)).card = S_f.card := by
      have hsc : S_f.card ≤ k := by
        calc S_f.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
          _ = k := by simp
      have hbij : (Finset.univ.filter (fun j : Fin k => j.val < S_f.card)).card =
          (Finset.range S_f.card).card := by
        refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
        · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
        · intro x₁ _ x₂ _ h; exact Fin.ext h
        · intro n hn
          have hns := Finset.mem_range.mp hn
          exact ⟨⟨n, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hns, rfl⟩
      simpa using hbij
    exact hne (Finset.eq_of_subset_of_card_le hsub1 (by omega)).symm
  have hmem : i ∈ S_f ↔ i.val < S_f.card := by
    conv_lhs => rw [hS_eq]
    simp
  simpa [S_f, BlockIso.dirType] using hmem

/-- Type 0 directions are unflipped. -/
theorem BlockIso.not_isFlipped_of_dirType_eq_zero (Φ : BlockIso A B) (hAdm : Admissible K V)
    {f : Direction K V} (hf : f ∈ A.dirs) (ht : Φ.dirType hAdm f = 0) :
    ¬ Φ.isFlipped f := by
  intro hfl
  have hmem : A.refill f ∈ Φ.flippedRefills :=
    Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, hfl⟩, rfl⟩
  rcases List.getElem_of_mem ((Φ.mem_orderedRefills_iff hAdm _).mpr hmem) with ⟨i, hi, heq⟩
  have hne : f.rep ((Φ.orderedRefills hAdm)[i]).val ≠ 0 :=
    heq ▸ A.refill_admissible f hf
  have hlt := (Φ.dirType_eval_ne_zero_iff hAdm hf ⟨i, hi⟩).mp hne
  omega

/-- Positive-type directions (`1 ≤ t ≤ k`) are flipped, have forced refill `t_f = r_{t-1}`,
    and evaluate constantly to `f(r_{t-1}) ≠ 0` on `r_0, ..., r_{t-1}` and `0` on `r_t, ..., r_{k-1}`. -/
theorem BlockIso.dirType_pos_spec (Φ : BlockIso A B) (hAdm : Admissible K V)
    {f : Direction K V} (hf : f ∈ A.dirs) (ht : 0 < Φ.dirType hAdm f) :
    Φ.isFlipped f ∧
    A.refill f = (Φ.orderedRefills hAdm)[Φ.dirType hAdm f - 1]'(by
      have := Φ.dirType_le hAdm f; omega) ∧
    (∀ (i : Fin (Φ.orderedRefills hAdm).length), i.val < Φ.dirType hAdm f →
      f.rep ((Φ.orderedRefills hAdm)[i.val]).val = f.rep (A.refill f).val) ∧
    (∀ (i : Fin (Φ.orderedRefills hAdm).length), Φ.dirType hAdm f ≤ i.val →
      f.rep ((Φ.orderedRefills hAdm)[i.val]).val = 0) := by
  have hk_pos : 0 < (Φ.orderedRefills hAdm).length := by
    have := Φ.dirType_le hAdm f; omega
  -- Helper: any i < dirType gives flipped f and f(r_i) = f(t_f)
  have hdet_i : ∀ (i : Fin (Φ.orderedRefills hAdm).length), i.val < Φ.dirType hAdm f →
      Φ.isFlipped f ∧ f.rep (A.refill f).val = f.rep ((Φ.orderedRefills hAdm)[i.val]).val := by
    intro i hi
    have hmem_i : (Φ.orderedRefills hAdm)[i.val] ∈ Φ.flippedRefills :=
      (Φ.mem_orderedRefills_iff hAdm _).mp (List.getElem_mem i.isLt)
    rcases Finset.mem_image.mp hmem_i with ⟨g, hg, hgeq⟩
    simp only [BlockIso.flippedDirs, Finset.mem_filter] at hg
    have hne : f.rep ((Φ.orderedRefills hAdm)[i.val]).val ≠ 0 :=
      (Φ.dirType_eval_ne_zero_iff hAdm hf i).mpr hi
    have h := detection Φ hAdm hg.1 hf hg.2 (hgeq.symm ▸ hne)
    exact ⟨h.1, by simpa [hgeq] using h.2⟩
  have hfl : Φ.isFlipped f := (hdet_i ⟨0, hk_pos⟩ ht).1
  -- Write A.refill f = rs[a] for some a < k
  have hmem_f : A.refill f ∈ Φ.flippedRefills :=
    Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, hfl⟩, rfl⟩
  rcases List.getElem_of_mem ((Φ.mem_orderedRefills_iff hAdm _).mpr hmem_f) with ⟨a, ha, haeq⟩
  -- Since f(rs[a]) = f(t_f) ≠ 0, a < dirType f
  have ha_lt : a < Φ.dirType hAdm f := by
    apply (Φ.dirType_eval_ne_zero_iff hAdm hf ⟨a, ha⟩).mp
    rw [haeq]; exact A.refill_admissible f hf
  -- If a < dirType f - 1, then rs[dirType f - 1] evaluates to 0 under f, contradiction!
  have ha_eq : a = Φ.dirType hAdm f - 1 := by
    by_contra hne
    have hlt : a < Φ.dirType hAdm f - 1 := by omega
    have ht1_lt : Φ.dirType hAdm f - 1 < (Φ.orderedRefills hAdm).length := by
      have := Φ.dirType_le hAdm f; omega
    have hzero := Φ.refill_eval_eq_zero_of_lt hAdm hf hfl ha ht1_lt hlt haeq.symm
    have hne0 := (Φ.dirType_eval_ne_zero_iff hAdm hf ⟨Φ.dirType hAdm f - 1, ht1_lt⟩).mpr (by dsimp; omega)
    exact hne0 hzero
  refine ⟨hfl, ?_, ?_, ?_⟩
  · subst ha_eq; exact haeq.symm
  · intro i hi; exact (hdet_i i hi).2.symm
  · intro i hi
    refine Classical.byContradiction fun hne => ?_
    have := (Φ.dirType_eval_ne_zero_iff hAdm hf i).mp hne
    omega

/-- Each positive type `j ∈ {1, ..., k}` is nonempty in `A.dirs`. -/
theorem BlockIso.exists_dir_of_dirType (Φ : BlockIso A B) (hAdm : Admissible K V)
    {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ (Φ.orderedRefills hAdm).length) :
    ∃ f ∈ A.dirs, Φ.dirType hAdm f = j := by
  have hmem : (Φ.orderedRefills hAdm)[j - 1]'(by omega) ∈ Φ.flippedRefills :=
    (Φ.mem_orderedRefills_iff hAdm _).mp (List.getElem_mem (by omega))
  rcases Finset.mem_image.mp hmem with ⟨f, hf, hfeq⟩
  simp only [BlockIso.flippedDirs, Finset.mem_filter] at hf
  refine ⟨f, hf.1, ?_⟩
  have ht_pos : 0 < Φ.dirType hAdm f := by
    have hlt := (Φ.dirType_eval_ne_zero_iff hAdm hf.1 ⟨j - 1, by omega⟩).mp
      (hfeq ▸ A.refill_admissible f hf.1)
    omega
  have hspec := (Φ.dirType_pos_spec hAdm hf.1 ht_pos).2.1
  have heq : (Φ.orderedRefills hAdm)[j - 1]'(by omega) =
      (Φ.orderedRefills hAdm)[Φ.dirType hAdm f - 1]'(by have := Φ.dirType_le hAdm f; omega) :=
    hfeq.symm.trans hspec
  have hidx := (List.nodup_iff_injective_getElem.mp (Φ.orderedRefills_nodup hAdm))
    (a₁ := ⟨j - 1, by omega⟩)
    (a₂ := ⟨Φ.dirType hAdm f - 1, by have := Φ.dirType_le hAdm f; omega⟩) heq
  simp at hidx
  omega

end StrictNestingAndTyping

section DensityBound

variable {A B : Presentation K V}

/-- Evaluation linear map `Dual K V →ₗ[K] (Fin k → K)` at a tuple of vectors `v`. -/
noncomputable def evalAtTuple {k : ℕ} (v : Fin k → V) : Module.Dual K V →ₗ[K] (Fin k → K) where
  toFun φ := fun i => φ (v i)
  map_add' φ ψ := by ext i; rfl
  map_smul' c φ := by ext i; rfl

/-- If `v : Fin k → V` is linearly independent over `K`, then `evalAtTuple v` is surjective. -/
lemma evalAtTuple_surjective {k : ℕ} {v : Fin k → V} (hv : LinearIndependent K v) :
    Function.Surjective (evalAtTuple (K := K) v) := by
  let S := Submodule.span K (Set.range v)
  let b : Basis (Fin k) K S := Basis.span hv
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  let proj : V →ₗ[K] S := Submodule.linearProjOfIsCompl S T hST
  intro y
  let g : S →ₗ[K] K := b.constr K y
  refine ⟨g.comp proj, ?_⟩
  ext i
  change g (proj (v i)) = y i
  have hmem : v i ∈ S := Submodule.subset_span ⟨i, rfl⟩
  have hproj : proj (v i) = ⟨v i, hmem⟩ := Submodule.linearProjOfIsCompl_apply_left hST ⟨v i, hmem⟩
  rw [hproj]
  have hbi : b i = ⟨v i, hmem⟩ := by
    ext
    exact Basis.span_apply hv i
  rw [← hbi]
  exact Basis.constr_basis b K y i

/-- Cardinality of any fiber of `evalAtTuple v` (for linearly independent `v : Fin k → V`)
    is `q^(d - k)`. -/
lemma card_filter_evalAtTuple [Fintype (Module.Dual K V)] {k : ℕ} {v : Fin k → V}
    (hv : LinearIndependent K v) (y : Fin k → K) :
    (Finset.univ.filter (fun φ : Module.Dual K V => evalAtTuple (K := K) v φ = y)).card =
      (Fintype.card K) ^ (Module.finrank K V - k) := by
  have h := card_filter_linearMap_eq_of_surjective (evalAtTuple (K := K) v)
    (evalAtTuple_surjective hv) y
  have hdual : Module.finrank K (Module.Dual K V) = Module.finrank K V :=
    Subspace.dual_finrank_eq
  have hfin : Module.finrank K (Fin k → K) = k := by simp
  rw [hdual, hfin] at h
  exact h

/-- **Theorem 3.4 (Part 3 — Sharp Upper Bound `n ≤ n_k(d, q)`)**:
    If `Φ : A → B` has `k = |Φ.flippedRefills|` distinct flipped refills, then
    `|D_A| ≤ n_k(d, q) = k * q^(d - k) + N_{d-k}(q)`. -/
theorem BlockIso.card_dirs_le_nBound (Φ : BlockIso A B) (hAdm : Admissible K V) :
    A.dirs.card ≤ nBound (Module.finrank K V) (Fintype.card K) Φ.flippedRefills.card := by
  set rs := Φ.orderedRefills hAdm
  set k := rs.length
  have hk_eq : k = Φ.flippedRefills.card := Φ.orderedRefills_length hAdm
  rw [← hk_eq]
  let v : Fin k → V := fun i => (rs[i.val]).val
  have hv : LinearIndependent K v := Φ.orderedRefills_linearIndependent hAdm
  haveI : Finite (Module.Dual K V) :=
    Finite.of_injective (fun f : Module.Dual K V => (f : V → K)) DFunLike.coe_injective
  haveI : Fintype (Module.Dual K V) := Fintype.ofFinite _
  -- Partition A.dirs by dirType ∈ {0, 1, ..., k}
  have hpart : A.dirs.card =
      (A.dirs.filter (fun f => Φ.dirType hAdm f = 0)).card +
      ∑ j : Fin k, (A.dirs.filter (fun f => Φ.dirType hAdm f = j.val + 1)).card := by
    have hunion : A.dirs = (A.dirs.filter (fun f => Φ.dirType hAdm f = 0)) ∪
        (Finset.univ : Finset (Fin k)).biUnion
          (fun j => A.dirs.filter (fun f => Φ.dirType hAdm f = j.val + 1)) := by
      ext f
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · intro hf
        by_cases h0 : Φ.dirType hAdm f = 0
        · exact Or.inl ⟨hf, h0⟩
        · right
          have hle : Φ.dirType hAdm f ≤ k := Φ.dirType_le hAdm f
          exact ⟨⟨Φ.dirType hAdm f - 1, by omega⟩, hf, by dsimp; omega⟩
      · rintro (⟨hf, _⟩ | ⟨_, hf, _⟩) <;> exact hf
    have hdisj0 : Disjoint (A.dirs.filter (fun f => Φ.dirType hAdm f = 0))
        ((Finset.univ : Finset (Fin k)).biUnion
          (fun j => A.dirs.filter (fun f => Φ.dirType hAdm f = j.val + 1))) := by
      rw [Finset.disjoint_left]
      intro f hf0 hfpos
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and] at hf0 hfpos
      rcases hfpos with ⟨j, _, hj⟩
      omega
    have hdisj_pos : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)))
        (fun j : Fin k => A.dirs.filter (fun f => Φ.dirType hAdm f = j.val + 1)) := by
      intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro f h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (Fin.ext (by omega))
    conv_lhs => rw [hunion]
    rw [Finset.card_union_of_disjoint hdisj0, Finset.card_biUnion hdisj_pos]
  -- Bound each positive type j + 1 by q^(d - k)
  have hpos_le : ∀ j : Fin k,
      (A.dirs.filter (fun f => Φ.dirType hAdm f = j.val + 1)).card ≤
        (Fintype.card K) ^ (Module.finrank K V - k) := by
    intro j
    let y : Fin k → K := fun i => if i.val ≤ j.val then 1 else 0
    rw [← card_filter_evalAtTuple hv y]
    have h0lt : 0 < k := Nat.zero_lt_of_lt j.isLt
    refine Finset.card_le_card_of_injOn
      (fun f => (f.rep ((rs[0]'h0lt).val))⁻¹ • f.rep) ?_ ?_
    · intro f hf
      simp only [Finset.mem_coe, Finset.mem_filter] at hf ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have ht_pos : 0 < Φ.dirType hAdm f := by omega
      have hspec := Φ.dirType_pos_spec hAdm hf.1 ht_pos
      have hf0_ne : f.rep ((rs[0]'h0lt).val) ≠ 0 :=
        (Φ.dirType_eval_ne_zero_iff hAdm hf.1 ⟨0, h0lt⟩).mpr (by dsimp; omega)
      have hf0_eq : f.rep ((rs[0]'h0lt).val) = f.rep (A.refill f).val :=
        hspec.2.2.1 ⟨0, h0lt⟩ (by dsimp; omega)
      ext i
      simp only [evalAtTuple, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
        smul_eq_mul, v, y]
      by_cases hij : i.val ≤ j.val
      · rw [if_pos hij]
        have hi_lt : i.val < Φ.dirType hAdm f := by omega
        have hfi_eq : f.rep (rs[i.val]).val = f.rep (A.refill f).val :=
          hspec.2.2.1 i hi_lt
        rw [hfi_eq, ← hf0_eq, inv_mul_cancel₀ hf0_ne]
      · rw [if_neg hij]
        have hi_ge : Φ.dirType hAdm f ≤ i.val := by omega
        have hfi0 : f.rep (rs[i.val]).val = 0 := hspec.2.2.2 i hi_ge
        rw [hfi0, mul_zero]
    · intro f₁ hf₁ f₂ hf₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hf₁ hf₂
      have hf1_ne : f₁.rep ((rs[0]'h0lt).val) ≠ 0 :=
        (Φ.dirType_eval_ne_zero_iff hAdm hf₁.1 ⟨0, h0lt⟩).mpr (by dsimp; omega)
      have hf2_ne : f₂.rep ((rs[0]'h0lt).val) ≠ 0 :=
        (Φ.dirType_eval_ne_zero_iff hAdm hf₂.1 ⟨0, h0lt⟩).mpr (by dsimp; omega)
      refine Classical.byContradiction fun hne => ?_
      apply (Direction.ne_iff_not_exists_smul.mp hne)
      refine ⟨Units.mk0 (f₂.rep ((rs[0]'h0lt).val) * (f₁.rep ((rs[0]'h0lt).val))⁻¹)
        (mul_ne_zero hf2_ne (inv_ne_zero hf1_ne)), ?_⟩
      rw [Units.smul_def, Units.val_mk0, mul_smul, heq, smul_smul, mul_inv_cancel₀ hf2_ne, one_smul]
  -- Bound Type 0 by N_{d-k}(q) = (q^(d-k) - 1) / (q - 1)
  have hzero_le : (A.dirs.filter (fun f => Φ.dirType hAdm f = 0)).card ≤
      Nproj (Fintype.card K) (Module.finrank K V - k) := by
    set T0 := A.dirs.filter (fun f => Φ.dirType hAdm f = 0)
    set K0 := (Finset.univ.filter (fun φ : Module.Dual K V => evalAtTuple (K := K) v φ = 0)).erase 0
    have hK0_card : K0.card = (Fintype.card K) ^ (Module.finrank K V - k) - 1 := by
      have h0mem : (0 : Module.Dual K V) ∈
          Finset.univ.filter (fun φ : Module.Dual K V => evalAtTuple (K := K) v φ = 0) := by
        simp [evalAtTuple]; rfl
      rw [Finset.card_erase_of_mem h0mem, card_filter_evalAtTuple hv 0]
    have hinj : (T0 ×ˢ (Finset.univ : Finset Kˣ)).card ≤ K0.card := by
      refine Finset.card_le_card_of_injOn (fun p : Direction K V × Kˣ => p.2 • p.1.rep) ?_ ?_
      · rintro ⟨f, c⟩ hp
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true, T0,
          Finset.mem_filter] at hp
        simp only [Finset.mem_coe, K0, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · intro h0
          rw [Units.smul_def, smul_eq_zero] at h0
          rcases h0 with hc0 | hf0
          · exact c.ne_zero hc0
          · exact f.rep_nonzero hf0
        · ext i
          simp only [evalAtTuple, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
            Units.smul_def, smul_eq_mul, Pi.zero_apply, v]
          have hfi0 : f.rep (rs[i.val]).val = 0 := by
            refine Classical.byContradiction fun hne => ?_
            have := (Φ.dirType_eval_ne_zero_iff hAdm hp.1 i).mp hne
            omega
          rw [hfi0, mul_zero]
      · rintro ⟨f₁, c₁⟩ _ ⟨f₂, c₂⟩ _ heq
        dsimp only at heq
        have hf_eq : f₁ = f₂ := by
          refine Classical.byContradiction fun hne => ?_
          apply (Direction.ne_iff_not_exists_smul.mp hne)
          refine ⟨c₂⁻¹ * c₁, ?_⟩
          rw [mul_smul, heq, inv_smul_smul]
        subst hf_eq
        have hc_eq : c₁ = c₂ := by
          obtain ⟨w, hw⟩ : ∃ w : V, f₁.rep w ≠ 0 := by
            refine Classical.byContradiction fun h => ?_
            push_neg at h
            exact f₁.rep_nonzero (LinearMap.ext h)
          have hval := congrFun (congrArg DFunLike.coe heq) w
          simp only [LinearMap.smul_apply, Units.smul_def, smul_eq_mul] at hval
          exact Units.ext (mul_right_cancel₀ hw hval)
        subst hc_eq
        rfl
    rw [Finset.card_product, Finset.card_univ, Fintype.card_units, hK0_card] at hinj
    unfold Nproj
    have hq1 : 0 < Fintype.card K - 1 := by
      have := admissible_two_le_card hAdm; omega
    exact (Nat.le_div_iff_mul_le hq1).mpr hinj
  -- Combine Type 0 and positive types
  unfold nBound
  have hsum_le : ∑ j : Fin k, (A.dirs.filter (fun f => Φ.dirType hAdm f = j.val + 1)).card ≤
      k * (Fintype.card K) ^ (Module.finrank K V - k) := by
    calc ∑ j : Fin k, (A.dirs.filter (fun f => Φ.dirType hAdm f = j.val + 1)).card
        ≤ ∑ _j : Fin k, (Fintype.card K) ^ (Module.finrank K V - k) :=
          Finset.sum_le_sum (fun j _ => hpos_le j)
      _ = k * (Fintype.card K) ^ (Module.finrank K V - k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- Corollary: `n ≤ n_k(d, q)` holds whenever `Φ` has at least `k` distinct flipped refills (`1 ≤ k`). -/
theorem BlockIso.card_dirs_le_nBound_of_le (Φ : BlockIso A B) (hAdm : Admissible K V)
    {k : ℕ} (hk1 : 1 ≤ k) (hle : k ≤ Φ.flippedRefills.card) :
    A.dirs.card ≤ nBound (Module.finrank K V) (Fintype.card K) k := by
  calc A.dirs.card
      ≤ nBound (Module.finrank K V) (Fintype.card K) Φ.flippedRefills.card :=
        Φ.card_dirs_le_nBound hAdm
    _ ≤ nBound (Module.finrank K V) (Fintype.card K) k :=
        nBound_antitone (admissible_two_le_card hAdm) hk1 hle (Φ.card_flippedRefills_le_dim hAdm)

end DensityBound

section ShiftedCycleConverseAndFactorization

/-- Helper: action of `cyclePerm rs` on `0`, `rs[i]`, and points outside `{0} ∪ rs`. -/
lemma cyclePerm_apply_zero {rs : List (Nonzero V)} (hnd : rs.Nodup) (hne : rs ≠ []) :
    cyclePerm rs 0 = (rs[0]'(List.length_pos_of_ne_nil hne)).val := by
  cases rs with
  | nil => exact absurd rfl hne
  | cons r₁ rest =>
    have hnd' : (0 :: r₁.val :: rest.map Subtype.val).Nodup := by
      simpa using cyclePerm_nodup hnd
    simpa [cyclePerm] using List.formPerm_apply_head 0 r₁.val (rest.map Subtype.val) hnd'

lemma cyclePerm_apply_getElem_lt {rs : List (Nonzero V)} (hnd : rs.Nodup)
    {i : ℕ} (hi : i + 1 < rs.length) :
    cyclePerm rs (rs[i]'(by omega)).val = (rs[i + 1]'hi).val := by
  have hnd' : (0 :: rs.map Subtype.val).Nodup := cyclePerm_nodup hnd
  have h := List.formPerm_apply_lt_getElem (0 :: rs.map Subtype.val) hnd' (i + 1) (by simp; omega)
  simpa [cyclePerm] using h

lemma cyclePerm_apply_last {rs : List (Nonzero V)} (hnd : rs.Nodup) (hne : rs ≠ []) :
    cyclePerm rs (rs[rs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) (by omega))).val = 0 := by
  cases rs with
  | nil => exact absurd rfl hne
  | cons r rest =>
    have hnd' : (0 :: (r :: rest).map Subtype.val).Nodup := cyclePerm_nodup hnd
    have hlen : (0 :: (r :: rest).map Subtype.val).length = (r :: rest).length + 1 := by simp
    have h := List.formPerm_apply_getElem (0 :: (r :: rest).map Subtype.val) hnd'
      (r :: rest).length (by simp)
    have hmod : ((r :: rest).length + 1) % (0 :: (r :: rest).map Subtype.val).length = 0 := by
      rw [hlen, Nat.mod_self]
    simp only [hmod, List.getElem_cons_zero] at h
    have hidx : (0 :: (r :: rest).map Subtype.val)[(r :: rest).length]'(by simp) =
        ((r :: rest)[(r :: rest).length - 1]'(by simp)).val := by
      simp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ, List.getElem_map]
    rw [hidx] at h
    exact h

lemma cyclePerm_apply_of_not_mem {rs : List (Nonzero V)} {x : V}
    (hx0 : x ≠ 0) (hx : ∀ r ∈ rs, x ≠ r.val) :
    cyclePerm rs x = x := by
  apply List.formPerm_apply_of_not_mem
  simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and]
  exact ⟨hx0, fun r hr hrx => hx r hr hrx.symm⟩

/-- A presentation `A` satisfies the *hierarchy typing condition* for a nodup nonempty list
    `rs = [r₁, ..., rₖ]` if every `d ∈ A.dirs` is either Type 0 (`d(r_i) = 0` for all `i`)
    or Type `j + 1` (`j < k`, `d(r_i) = d(r_0) ≠ 0` for `i ≤ j`, `d(r_i) = 0` for `i > j`,
    and `A.refill d = r_j`). -/
def SatisfiesHierarchyTyping (A : Presentation K V) (rs : List (Nonzero V)) : Prop :=
  ∀ d ∈ A.dirs,
    (∀ r ∈ rs, d.rep r.val = 0) ∨
    ∃ (j : ℕ) (hj : j < rs.length),
      A.refill d = rs[j] ∧
      (∀ (i : ℕ) (hi : i < rs.length), i ≤ j → d.rep (rs[i]).val = d.rep (A.refill d).val) ∧
      (∀ (i : ℕ) (hi : i < rs.length), j < i → d.rep (rs[i]).val = 0)

/-- Transported evaluation on Type 0: `d(C(x)) = d(x)` identically for all `x : V`! -/
lemma rep_shiftedCycleV_type0 {rs : List (Nonzero V)} (hnd : rs.Nodup) (hne : rs ≠ [])
    {d : Direction K V} (h0 : ∀ r ∈ rs, d.rep r.val = 0) (x : V) :
    d.rep (shiftedCycleV rs x) = d.rep x := by
  cases hrs : rs with
  | nil => exact absurd hrs hne
  | cons r₁ rest =>
    subst hrs
    simp only [shiftedCycleV, Equiv.trans_apply, Equiv.subRight_apply, map_sub]
    have hr1 : d.rep r₁.val = 0 := h0 r₁ (by simp)
    rw [hr1, sub_zero]
    by_cases hx0 : x = 0
    · subst hx0
      rw [cyclePerm_apply_zero hnd (by simp), map_zero]
      exact hr1
    · by_cases hxin : ∃ r ∈ (r₁ :: rest), x = r.val
      · rcases hxin with ⟨r, hr, rfl⟩
        rcases List.getElem_of_mem hr with ⟨i, hi, rfl⟩
        rw [h0 _ hr]
        by_cases hlast : i + 1 < (r₁ :: rest).length
        · rw [cyclePerm_apply_getElem_lt hnd hlast]
          exact h0 _ (List.getElem_mem hlast)
        · have hi_last : i = (r₁ :: rest).length - 1 := by omega
          subst hi_last
          rw [cyclePerm_apply_last hnd (by simp), map_zero]
      · push_neg at hxin
        rw [cyclePerm_apply_of_not_mem hx0 hxin]

/-- Transported evaluation on Type `j + 1`:
    * `d(C(r_j)) = -d(r_j)`,
    * for all `x : Nonzero V` with `x ≠ r_j`, `d(C(x)) = d(x) - d(r_j)`. -/
lemma rep_shiftedCycleV_typePos_self {rs : List (Nonzero V)} (hnd : rs.Nodup) (hne : rs ≠ [])
    {d : Direction K V} {j : ℕ} (hj : j < rs.length)
    (hle : ∀ (i : ℕ) (hi : i < rs.length), i ≤ j → d.rep (rs[i]).val = d.rep (rs[j]).val)
    (hgt : ∀ (i : ℕ) (hi : i < rs.length), j < i → d.rep (rs[i]).val = 0) :
    d.rep (shiftedCycleV rs (rs[j]).val) = -d.rep (rs[j]).val := by
  have h0lt : 0 < rs.length := Nat.zero_lt_of_lt hj
  have hshift : ∀ y : V, shiftedCycleV rs y = cyclePerm rs y - (rs[0]'h0lt).val := by
    cases rs with
    | nil => exact absurd rfl hne
    | cons r₁ rest => intro y; rfl
  rw [hshift, map_sub, hle 0 h0lt (Nat.zero_le j)]
  by_cases hlast : j + 1 < rs.length
  · rw [cyclePerm_apply_getElem_lt hnd hlast, hgt (j + 1) hlast (by omega), zero_sub]
  · have hj_last : j = rs.length - 1 := by omega
    have hT : cyclePerm rs (rs[j]).val = 0 := by
      have h := cyclePerm_apply_last hnd hne
      simpa [hj_last] using h
    rw [hT, map_zero, zero_sub]

lemma rep_shiftedCycleV_typePos_ne {rs : List (Nonzero V)} (hnd : rs.Nodup) (hne : rs ≠ [])
    {d : Direction K V} {j : ℕ} (hj : j < rs.length)
    (hle : ∀ (i : ℕ) (hi : i < rs.length), i ≤ j → d.rep (rs[i]).val = d.rep (rs[j]).val)
    (hgt : ∀ (i : ℕ) (hi : i < rs.length), j < i → d.rep (rs[i]).val = 0)
    {x : Nonzero V} (hxj : x ≠ rs[j]) :
    d.rep (shiftedCycleV rs x.val) = d.rep x.val - d.rep (rs[j]).val := by
  have h0lt : 0 < rs.length := Nat.zero_lt_of_lt hj
  have hshift : ∀ y : V, shiftedCycleV rs y = cyclePerm rs y - (rs[0]'h0lt).val := by
    cases rs with
    | nil => exact absurd rfl hne
    | cons r₁ rest => intro y; rfl
  rw [hshift, map_sub, hle 0 h0lt (Nat.zero_le j)]
  congr 1
  by_cases hxin : ∃ r ∈ rs, x.val = r.val
  · rcases hxin with ⟨r, hr, hxreq⟩
    have hxr : x = r := Subtype.ext hxreq
    subst hxr
    rcases List.getElem_of_mem hr with ⟨i, hi, rfl⟩
    have hij_ne : i ≠ j := fun h => hxj (by subst h; rfl)
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt'
    · have hi1 : i + 1 < rs.length := by omega
      rw [cyclePerm_apply_getElem_lt hnd hi1, hle (i + 1) hi1 (by omega), hle i hi (by omega)]
    · rw [hgt i hi hgt']
      by_cases hlast : i + 1 < rs.length
      · rw [cyclePerm_apply_getElem_lt hnd hlast, hgt (i + 1) hlast (by omega)]
      · have hi_last : i = rs.length - 1 := by omega
        have hT : cyclePerm rs (rs[i]).val = 0 := by
          have h := cyclePerm_apply_last hnd hne
          simpa [hi_last] using h
        rw [hT, map_zero]
  · push_neg at hxin
    rw [cyclePerm_apply_of_not_mem x.property hxin]

/-- Transported presentation `C(A)` under an admissible shifted cycle `C_{r₁,...,rₖ}`:
    same retained directions `A.dirs`, with transported refills `t'_d = C(t_d)`. -/
noncomputable def Presentation.transportByCycle (A : Presentation K V)
    {rs : List (Nonzero V)} (hnd : rs.Nodup) (hne : rs ≠ [])
    (htype : SatisfiesHierarchyTyping A rs) : Presentation K V where
  dirs := A.dirs
  dirs_nonempty := A.dirs_nonempty
  refill d := shiftedCycle hnd (A.refill d)
  refill_admissible d hd := by
    rcases htype d hd with h0 | ⟨j, hj, hrf, hle, hgt⟩
    · change d.rep (shiftedCycleV rs (A.refill d).val) ≠ 0
      rw [rep_shiftedCycleV_type0 hnd hne h0]
      exact A.refill_admissible d hd
    · change d.rep (shiftedCycleV rs (A.refill d).val) ≠ 0
      rw [hrf]
      rw [rep_shiftedCycleV_typePos_self hnd hne hj (by simpa [hrf] using hle) hgt]
      rw [neg_ne_zero, ← hrf]
      exact A.refill_admissible d hd

/-- Reusable Type-0 padded-block image under `shiftedCycle hnd`. -/
lemma shiftedCycle_map_padded_type0 (A : Presentation K V)
    {rs : List (Nonzero V)} (hnd : rs.Nodup) (hne : rs ≠ [])
    (htype : SatisfiesHierarchyTyping A rs)
    {d : Direction K V} (hd : d ∈ A.dirs) (h0 : ∀ r ∈ rs, d.rep r.val = 0) :
    (A.padded d).map (shiftedCycle hnd).toEmbedding =
      (A.transportByCycle hnd hne htype).padded d := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
    simp only [Presentation.padded, paddedBlock, puncturedKer, Finset.mem_insert,
      Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with rfl | hx0
    · exact Or.inl rfl
    · right
      change d.rep (shiftedCycleV rs x.val) = 0
      rw [rep_shiftedCycleV_type0 hnd hne h0, hx0]
  · rw [Finset.card_map, Presentation.padded, Presentation.padded,
      card_paddedBlock d (A.refill_admissible d hd),
      card_paddedBlock d ((A.transportByCycle hnd hne htype).refill_admissible d hd)]

/-- Reusable Type-0 intact-block image under `shiftedCycle hnd`. -/
lemma shiftedCycle_map_intact_type0 {rs : List (Nonzero V)} (hnd : rs.Nodup) (hne : rs ≠ [])
    {d : Direction K V} (h0 : ∀ r ∈ rs, d.rep r.val = 0) (a : Kˣ) :
    (intactBlock d a).map (shiftedCycle hnd).toEmbedding = intactBlock d a := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
    simp only [intactBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    change d.rep (shiftedCycleV rs x.val) = (a : K)
    rw [rep_shiftedCycleV_type0 hnd hne h0, hx]
  · rw [Finset.card_map, card_intactBlock]

/-- Reusable positive-type padded-block image under `shiftedCycle hnd`: `P_d ↦ H_{d, -u}`. -/
lemma shiftedCycle_map_padded_typePos (A : Presentation K V)
    {rs : List (Nonzero V)} (hnd : rs.Nodup) (hne : rs ≠ [])
    {d : Direction K V} (hd : d ∈ A.dirs) {j : ℕ} (hj : j < rs.length)
    (hrf : A.refill d = rs[j])
    (hle : ∀ (i : ℕ) (hi : i < rs.length), i ≤ j → d.rep (rs[i]).val = d.rep (A.refill d).val)
    (hgt : ∀ (i : ℕ) (hi : i < rs.length), j < i → d.rep (rs[i]).val = 0) :
    (A.padded d).map (shiftedCycle hnd).toEmbedding = intactBlock d (-(A.refillUnit d hd)) := by
  have hle' : ∀ (i : ℕ) (hi : i < rs.length), i ≤ j → d.rep (rs[i]).val = d.rep (rs[j]).val := by
    simpa [hrf] using hle
  have hu_val : ((A.refillUnit d hd : Kˣ) : K) = d.rep (rs[j]).val := by
    simp [Presentation.refillUnit, hrf]
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
    simp only [Presentation.padded, paddedBlock, puncturedKer, Finset.mem_insert,
      Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [intactBlock, Finset.mem_filter, Finset.mem_univ, true_and, Units.val_neg, hu_val]
    change d.rep (shiftedCycleV rs x.val) = -d.rep (rs[j]).val
    rcases hx with rfl | hx0
    · rw [hrf]
      exact rep_shiftedCycleV_typePos_self hnd hne hj hle' hgt
    · have hxj : x ≠ rs[j] := fun h => A.refill_admissible d hd (by rw [hrf, ← h]; exact hx0)
      rw [rep_shiftedCycleV_typePos_ne hnd hne hj hle' hgt hxj, hx0, zero_sub]
  · rw [Finset.card_map, Presentation.padded, card_paddedBlock d (A.refill_admissible d hd),
      card_intactBlock]

/-- Reusable positive-type intact-endpoint image under `shiftedCycle hnd`: `H_{d, u} ↦ P'_d`. -/
lemma shiftedCycle_map_endpointIntact_typePos (A : Presentation K V)
    {rs : List (Nonzero V)} (hnd : rs.Nodup) (hne : rs ≠ [])
    (htype : SatisfiesHierarchyTyping A rs)
    {d : Direction K V} (hd : d ∈ A.dirs) {j : ℕ} (hj : j < rs.length)
    (hrf : A.refill d = rs[j])
    (hle : ∀ (i : ℕ) (hi : i < rs.length), i ≤ j → d.rep (rs[i]).val = d.rep (A.refill d).val)
    (hgt : ∀ (i : ℕ) (hi : i < rs.length), j < i → d.rep (rs[i]).val = 0) :
    (A.endpointIntact d hd).map (shiftedCycle hnd).toEmbedding =
      (A.transportByCycle hnd hne htype).padded d := by
  have hle' : ∀ (i : ℕ) (hi : i < rs.length), i ≤ j → d.rep (rs[i]).val = d.rep (rs[j]).val := by
    simpa [hrf] using hle
  have hu_val : ((A.refillUnit d hd : Kˣ) : K) = d.rep (rs[j]).val := by
    simp [Presentation.refillUnit, hrf]
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
    simp only [Presentation.endpointIntact, intactBlock, Finset.mem_filter, Finset.mem_univ,
      true_and, hu_val] at hx
    simp only [Presentation.padded, paddedBlock, puncturedKer, Finset.mem_insert,
      Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hxj : x = rs[j]
    · left; simp [Presentation.transportByCycle, hrf, hxj]
    · right
      change d.rep (shiftedCycleV rs x.val) = 0
      rw [rep_shiftedCycleV_typePos_ne hnd hne hj hle' hgt hxj, hx, sub_self]
  · rw [Finset.card_map, Presentation.endpointIntact, card_intactBlock, Presentation.padded,
      card_paddedBlock d ((A.transportByCycle hnd hne htype).refill_admissible d hd)]

/-- Reusable positive-type center image under `shiftedCycle hnd`: `H_{d, a} ↦ H_{d, a - u}`. -/
lemma shiftedCycle_map_center_typePos (A : Presentation K V)
    {rs : List (Nonzero V)} (hnd : rs.Nodup) (hne : rs ≠ [])
    {d : Direction K V} (hd : d ∈ A.dirs) {j : ℕ} (hj : j < rs.length)
    (hrf : A.refill d = rs[j])
    (hle : ∀ (i : ℕ) (hi : i < rs.length), i ≤ j → d.rep (rs[i]).val = d.rep (A.refill d).val)
    (hgt : ∀ (i : ℕ) (hi : i < rs.length), j < i → d.rep (rs[i]).val = 0)
    (a : Kˣ) (ha : a ≠ A.refillUnit d hd) :
    (intactBlock d a).map (shiftedCycle hnd).toEmbedding =
      intactBlock d (Units.mk0 ((a : K) - ((A.refillUnit d hd : Kˣ) : K))
        (sub_ne_zero.mpr (fun h => ha (Units.ext h)))) := by
  have hle' : ∀ (i : ℕ) (hi : i < rs.length), i ≤ j → d.rep (rs[i]).val = d.rep (rs[j]).val := by
    simpa [hrf] using hle
  have hu_val : ((A.refillUnit d hd : Kˣ) : K) = d.rep (rs[j]).val := by
    simp [Presentation.refillUnit, hrf]
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
    simp only [intactBlock, Finset.mem_filter, Finset.mem_univ, true_and, Units.val_mk0, hu_val] at hx ⊢
    have hxj : x ≠ rs[j] := by
      intro h; subst h
      exact ha (Units.ext (hx.symm.trans hu_val.symm))
    change d.rep (shiftedCycleV rs x.val) = (a : K) - d.rep (rs[j]).val
    rw [rep_shiftedCycleV_typePos_ne hnd hne hj hle' hgt hxj, hx]
  · rw [Finset.card_map, card_intactBlock, card_intactBlock]

/-- **Theorem 3.4 (Part 4a — Shifted Cycle Converse)**: Any presentation `A` obeying the
    hierarchy typing condition for nodup `rs = [r₁, ..., rₖ]` (`k ≥ 1`) admits the
    shifted `(k + 1)`-cycle block-family isomorphism `C : A → C(A)`, flipping precisely
    the positive-type directions. -/
noncomputable def shiftedCycleIso (A : Presentation K V)
    {rs : List (Nonzero V)} (hnd : rs.Nodup) (hne : rs ≠ [])
    (htype : SatisfiesHierarchyTyping A rs) :
    BlockIso A (A.transportByCycle hnd hne htype) where
  toEquiv := shiftedCycle hnd
  map_blocks := by
    set C := shiftedCycle hnd
    set B := A.transportByCycle hnd hne htype
    have hclass : ∀ d ∈ A.dirs,
        (A.classBlocks d).image (Finset.map C.toEmbedding) = B.classBlocks d := by
      intro d hd
      rcases htype d hd with h0 | ⟨j, hj, hrf, hle, hgt⟩
      · have hp : (A.padded d).map C.toEmbedding = B.padded d :=
          shiftedCycle_map_padded_type0 A hnd hne htype hd h0
        have hi : ∀ a : Kˣ, (intactBlock d a).map C.toEmbedding = intactBlock d a :=
          shiftedCycle_map_intact_type0 hnd hne h0
        ext blk
        simp only [Presentation.classBlocks, Finset.image_insert, Finset.mem_insert,
          Finset.mem_image, Finset.mem_univ, true_and, hp]
        constructor
        · rintro (rfl | ⟨b, ⟨a, rfl⟩, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨a, (hi a).symm⟩
        · rintro (rfl | ⟨a, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨intactBlock d a, ⟨a, rfl⟩, hi a⟩
      · set u : Kˣ := A.refillUnit d hd
        have hp : (A.padded d).map C.toEmbedding = intactBlock d (-u) :=
          shiftedCycle_map_padded_typePos A hnd hne hd hj hrf hle hgt
        have he : (intactBlock d u).map C.toEmbedding = B.padded d :=
          shiftedCycle_map_endpointIntact_typePos A hnd hne htype hd hj hrf hle hgt
        have hc : ∀ (a : Kˣ) (ha : a ≠ u),
            (intactBlock d a).map C.toEmbedding =
              intactBlock d (Units.mk0 ((a : K) - (u : K)) (sub_ne_zero.mpr (fun h => ha (Units.ext h)))) :=
          shiftedCycle_map_center_typePos A hnd hne hd hj hrf hle hgt
        ext blk
        simp only [Presentation.classBlocks, Finset.image_insert, Finset.mem_insert,
          Finset.mem_image, Finset.mem_univ, true_and, hp]
        constructor
        · rintro (rfl | ⟨b, ⟨a, rfl⟩, rfl⟩)
          · exact Or.inr ⟨-u, rfl⟩
          · by_cases hau : a = u
            · subst hau; exact Or.inl he
            · exact Or.inr ⟨Units.mk0 ((a : K) - (u : K)) (sub_ne_zero.mpr (fun h => hau (Units.ext h))),
                (hc a hau).symm⟩
        · rintro (rfl | ⟨b, rfl⟩)
          · exact Or.inr ⟨intactBlock d u, ⟨u, rfl⟩, he⟩
          · by_cases hbu : b = -u
            · subst hbu; exact Or.inl rfl
            · have hne0 : (b : K) + (u : K) ≠ 0 := by
                intro h0
                apply hbu
                apply Units.ext
                simp [Units.val_neg]
                exact eq_neg_of_add_eq_zero_left h0
              let a : Kˣ := Units.mk0 ((b : K) + (u : K)) hne0
              have hau : a ≠ u := by
                intro h
                have hv : (b : K) + (u : K) = (u : K) := congrArg Units.val h
                have hb0 : (b : K) = 0 := by
                  have h1 : (b : K) + (u : K) = 0 + (u : K) := by simp [hv]
                  exact add_right_cancel h1
                exact b.ne_zero hb0
              refine Or.inr ⟨intactBlock d a, ⟨a, rfl⟩, ?_⟩
              rw [hc a hau]
              congr 1
              apply Units.ext
              simp [a]
    -- Union over all d ∈ A.dirs
    unfold Presentation.blocks
    have hbi : (A.dirs.biUnion (fun d => A.classBlocks d)).image (Finset.map C.toEmbedding) =
        A.dirs.biUnion (fun d => (A.classBlocks d).image (Finset.map C.toEmbedding)) := by
      ext blk
      simp only [Finset.mem_image, Finset.mem_biUnion]
      constructor
      · rintro ⟨b, ⟨d, hd, hbd⟩, rfl⟩
        exact ⟨d, hd, b, hbd, rfl⟩
      · rintro ⟨d, hd, b, hbd, rfl⟩
        exact ⟨b, ⟨d, hd, hbd⟩, rfl⟩
    rw [hbi]
    exact Finset.biUnion_congr rfl (fun d hd => hclass d hd)

/-- Every isomorphism `Φ : A → B` with `k ≥ 1` distinct flipped refills satisfies the
    hierarchy typing condition for `rs = Φ.orderedRefills hAdm`. -/
lemma BlockIso.satisfiesHierarchyTyping (Φ : BlockIso A B) (hAdm : Admissible K V) :
    SatisfiesHierarchyTyping A (Φ.orderedRefills hAdm) := by
  intro d hd
  by_cases ht : Φ.dirType hAdm d = 0
  · left
    intro r hr
    rcases List.getElem_of_mem hr with ⟨i, hi, rfl⟩
    by_contra hne
    have := (Φ.dirType_eval_ne_zero_iff hAdm hd ⟨i, hi⟩).mp hne
    omega
  · right
    have ht_pos : 0 < Φ.dirType hAdm d := Nat.pos_of_ne_zero ht
    have hle_k := Φ.dirType_le hAdm d
    have hspec := Φ.dirType_pos_spec hAdm hd ht_pos
    refine ⟨Φ.dirType hAdm d - 1, by omega, hspec.2.1, ?_, ?_⟩
    · intro i hi hij
      exact hspec.2.2.1 ⟨i, hi⟩ (by dsimp; omega)
    · intro i hi hji
      exact hspec.2.2.2 ⟨i, hi⟩ (by dsimp; omega)

/-- **Theorem 3.4 (Part 4b — Factorization `Φ = Ψ ∘ C_{r₁,...,rₖ}` with `Ψ` Unflipped)**:
    For any `Φ : A → B` with `k ≥ 1` distinct flipped refills `rs = Φ.orderedRefills hAdm`,
    there exists an unflipped isomorphism `Ψ : C(A) → B` such that `Φ = Ψ ∘ C_{r₁,...,rₖ}`
    (i.e. `Φ.toEquiv = (shiftedCycle hnd).trans Ψ.toEquiv`), and this factorization is unique
    for the ordered tuple of flipped refills of `Φ`. -/
theorem BlockIso.factor_shiftedCycle (Φ : BlockIso A B) (hAdm : Admissible K V)
    (hk : Φ.flippedRefills.Nonempty) :
    let rs := Φ.orderedRefills hAdm
    let hnd := Φ.orderedRefills_nodup hAdm
    let hne : rs ≠ [] := by
      intro h
      have h0 : Φ.flippedRefills.card = 0 := by
        rw [← Φ.orderedRefills_length hAdm]
        change rs.length = 0
        rw [h]; rfl
      exact hk.ne_empty (Finset.card_eq_zero.mp h0)
    let C_iso := shiftedCycleIso A hnd hne (Φ.satisfiesHierarchyTyping hAdm)
    ∃ Ψ : BlockIso (A.transportByCycle hnd hne (Φ.satisfiesHierarchyTyping hAdm)) B,
      Ψ.IsUnflippedIso ∧
      (∀ x : Nonzero V, Φ.toEquiv x = Ψ.toEquiv (C_iso.toEquiv x)) ∧
      (∀ Ψ' : BlockIso (A.transportByCycle hnd hne (Φ.satisfiesHierarchyTyping hAdm)) B,
        (∀ x : Nonzero V, Φ.toEquiv x = Ψ'.toEquiv (C_iso.toEquiv x)) → Ψ'.toEquiv = Ψ.toEquiv) := by
  intro rs hnd hne C_iso
  let Ψ := C_iso.symm.trans Φ
  refine ⟨Ψ, ?_, ?_, ?_⟩
  · -- Prove Ψ is unflipped: for every d ∈ C(A).dirs = A.dirs, Ψ(P'_d) is padded in B
    rw [BlockIso.IsUnflippedIso, Finset.eq_empty_iff_forall_not_mem]
    intro d hd
    simp only [BlockIso.flippedDirs, Finset.mem_filter] at hd
    rcases hd with ⟨hdA, hflΨ⟩
    have hdA' : d ∈ A.dirs := hdA
    have hmap_comp : ∀ b : Finset (Nonzero V),
        Ψ.mapBlock (C_iso.mapBlock b) = Φ.mapBlock b := by
      intro b; ext y
      simp only [Ψ, BlockIso.trans, BlockIso.symm, BlockIso.mapBlock, Finset.mem_map,
        Equiv.toEmbedding_apply, Equiv.trans_apply]
      constructor
      · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, by simp⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨C_iso.toEquiv x, ⟨x, hx, rfl⟩, by simp⟩
    have htype := Φ.satisfiesHierarchyTyping hAdm d hdA'
    rcases htype with h0 | ⟨j, hj, hrf, hle, hgt⟩
    · -- Type 0: C_iso(P_d) = P'_d and d is unflipped under Φ
      have hnotfl : ¬ Φ.isFlipped d := by
        apply Φ.not_isFlipped_of_dirType_eq_zero hAdm hdA'
        refine Classical.byContradiction fun ht0 => ?_
        have hpos : 0 < Φ.dirType hAdm d := Nat.pos_of_ne_zero ht0
        have h0lt : 0 < rs.length := List.length_pos_of_ne_nil hne
        have hne0 := (Φ.dirType_eval_ne_zero_iff hAdm hdA' ⟨0, h0lt⟩).mpr (by dsimp; omega)
        exact hne0 (h0 _ (List.getElem_mem h0lt))
      have hCP : C_iso.mapBlock (A.padded d) =
          (A.transportByCycle hnd hne (Φ.satisfiesHierarchyTyping hAdm)).padded d := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
          simp only [Presentation.padded, paddedBlock, puncturedKer, Finset.mem_insert,
            Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rcases hx with rfl | hx0
          · exact Or.inl rfl
          · right
            change d.rep (shiftedCycleV rs x.val) = 0
            rw [rep_shiftedCycleV_type0 hnd hne h0, hx0]
        · rw [BlockIso.card_mapBlock, Presentation.padded, Presentation.padded,
            card_paddedBlock d (A.refill_admissible d hdA'),
            card_paddedBlock d ((A.transportByCycle hnd hne (Φ.satisfiesHierarchyTyping hAdm)).refill_admissible d hdA')]
      have hΨ_unf : Ψ.isUnflipped d := by
        rw [Φ.not_isFlipped_iff_isUnflipped hAdm hdA'] at hnotfl
        rcases hnotfl with ⟨d', hd', heq⟩
        refine ⟨d', hd', ?_⟩
        rw [← hCP, hmap_comp, heq]
      exact ((Ψ.not_isFlipped_iff_isUnflipped hAdm hdA).mpr hΨ_unf) hflΨ
    · -- Type j + 1: C_iso(H_{d, u}) = P'_d and d is flipped under Φ, so Φ(H_{d, u}) = P'_{ρ(d)}
      have ht_pos : 0 < Φ.dirType hAdm d := by
        have hne0 : d.rep (rs[j]).val ≠ 0 := hrf ▸ A.refill_admissible d hdA'
        have := (Φ.dirType_eval_ne_zero_iff hAdm hdA' ⟨j, hj⟩).mp hne0
        dsimp at this
        omega
      have hflΦ : Φ.isFlipped d := (Φ.dirType_pos_spec hAdm hdA' ht_pos).1
      have hle' : ∀ (i : ℕ) (hi : i < rs.length), i ≤ j → d.rep (rs[i]).val = d.rep (rs[j]).val := by
        simpa [hrf] using hle
      have hCE : C_iso.mapBlock (A.endpointIntact d hdA') =
          (A.transportByCycle hnd hne (Φ.satisfiesHierarchyTyping hAdm)).padded d := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
          simp only [Presentation.endpointIntact, Presentation.refillUnit, intactBlock,
            Finset.mem_filter, Finset.mem_univ, true_and, Units.val_mk0, hrf] at hx
          simp only [Presentation.padded, paddedBlock, puncturedKer, Finset.mem_insert,
            Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hxj : x = rs[j]
          · left; simp [Presentation.transportByCycle, hrf, hxj, C_iso, shiftedCycleIso, rs]
          · right
            change d.rep (shiftedCycleV rs x.val) = 0
            rw [rep_shiftedCycleV_typePos_ne hnd hne hj hle' hgt hxj, hx, sub_self]
        · rw [BlockIso.card_mapBlock, Presentation.endpointIntact, card_intactBlock,
            Presentation.padded,
            card_paddedBlock d ((A.transportByCycle hnd hne (Φ.satisfiesHierarchyTyping hAdm)).refill_admissible d hdA')]
      have hΨ_unf : Ψ.isUnflipped d := by
        refine ⟨Φ.dirMap hAdm d, Φ.dirMap_mem hAdm hdA', ?_⟩
        rw [← hCE, hmap_comp, Φ.mapBlock_endpointIntact_of_isFlipped hAdm hdA' hflΦ]
      exact ((Ψ.not_isFlipped_iff_isUnflipped hAdm hdA).mpr hΨ_unf) hflΨ
  · intro x
    simp [Ψ, BlockIso.trans, BlockIso.symm]
  · intro Ψ' hcomp
    apply Equiv.ext
    intro x
    have h := hcomp (C_iso.toEquiv.symm x)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm

end ShiftedCycleConverseAndFactorization

end AffineRigidity
