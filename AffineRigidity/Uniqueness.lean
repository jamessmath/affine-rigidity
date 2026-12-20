import AffineRigidity.FlipHierarchy
import Mathlib.GroupTheory.Coset.Card

set_option linter.unusedSectionVars false

/-!
# Proposition 3.5 — Uniqueness of Semilinear Shifted-Cycle Maps (`Affine_Rigidity_v2_1.pdf`)

Formalizes Proposition 3.5:
Suppose `L₁ ∘ C_{r₁,...,rₖ} = L₂ ∘ C_{s₁,...,sₗ}` on `X = V \ {0}` with
`L₁, L₂ ∈ ΓL(d, q)` and nodup lists `rs, ss` of lengths `k, ℓ`.
Whenever `q^d > 2(k + ℓ + 1)` — which holds for all `k, ℓ ≤ d` when `q ≥ 3, d ≥ 3`
or `q = 2, d ≥ 5`, and for all `k + ℓ ≤ 6` (in particular `k, ℓ ≤ 2`) when
`q = 2, d = 4` — we have `rs = ss` (hence `k = ℓ`), `L₁.toEquiv = L₂.toEquiv`,
and `L₁.aut = L₂.aut`.
-/

namespace AffineRigidity

open scoped Classical

section AffineAgreement

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

/-- If an additive homomorphism `Δ : V →+ V` takes a constant value `c₀` on strictly more
    than half of a finite abelian group `V`, then `Δ = 0` and `c₀ = 0`. -/
lemma addMonoidHom_eq_zero_of_card_eq_const_gt_half (Δ : V →+ V) (c₀ : V)
    (hgt : Fintype.card V < 2 * (Finset.univ.filter (fun x : V => Δ x = c₀)).card) :
    (∀ x : V, Δ x = 0) ∧ c₀ = 0 := by
  set S := Finset.univ.filter (fun x : V => Δ x = c₀)
  have hS_ne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty] at hgt
    omega
  rcases hS_ne with ⟨x₀, hx₀⟩
  have hx₀_eq : Δ x₀ = c₀ := (Finset.mem_filter.mp hx₀).2
  -- S has the same cardinality as ker Δ via v ↦ x₀ + v
  have hcard_ker : S.card = Fintype.card Δ.ker := by
    symm
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun (v : Δ.ker) _ => x₀ + v.val) ?_ ?_ ?_
    · intro v _
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, map_add,
        AddMonoidHom.mem_ker.mp v.property, hx₀_eq, add_zero]
    · intro v₁ _ v₂ _ h
      exact Subtype.ext (add_left_cancel h)
    · intro x hx
      have hx_eq : Δ x = c₀ := (Finset.mem_filter.mp hx).2
      refine ⟨⟨x - x₀, ?_⟩, Finset.mem_univ _, add_sub_cancel x₀ x⟩
      simp only [AddMonoidHom.mem_ker, map_sub, hx_eq, hx₀_eq, sub_self]
  -- By Lagrange's theorem, |ker Δ| divides |V|
  have hdvd_nat : Nat.card Δ.ker ∣ Nat.card V :=
    AddSubgroup.card_addSubgroup_dvd_card Δ.ker
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hdvd_nat
  rcases hdvd_nat with ⟨q, hq⟩
  have hq_pos : 0 < q := by
    refine Classical.byContradiction fun h0 => ?_
    have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at hq
    have := Fintype.card_pos (α := V)
    omega
  have hq1 : q = 1 := by
    rw [hcard_ker] at hgt
    rw [hq] at hgt
    nlinarith
  have hcard_eq : Nat.card Δ.ker = Nat.card V := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hq, hq1, mul_one]
  have hker_top : Δ.ker = ⊤ :=
    AddSubgroup.eq_top_of_card_eq Δ.ker hcard_eq
  have hΔ0 : ∀ x : V, Δ x = 0 := by
    intro x
    have hxmem : x ∈ Δ.ker := by rw [hker_top]; trivial
    exact AddMonoidHom.mem_ker.mp hxmem
  exact ⟨hΔ0, by rw [← hx₀_eq, hΔ0 x₀]⟩

end AffineAgreement

section CycleInjectivity

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

/-- Two nodup lists `rs, ss : List (Nonzero V)` with equal `(k + 1)`-cycles `T_{rs} = T_{ss}`
    must be equal as lists. -/
lemma eq_of_cyclePerm_eq {rs ss : List (Nonzero V)} (hrs : rs.Nodup) (hss : ss.Nodup)
    (heq : cyclePerm rs = cyclePerm ss) : rs = ss := by
  have hstep : ∀ n : ℕ,
      (∀ i < n, (i < rs.length ↔ i < ss.length) ∧
        ∀ (hir : i < rs.length) (his : i < ss.length), rs[i] = ss[i]) →
      (n < rs.length ↔ n < ss.length) ∧
      (∀ (hnr : n < rs.length) (hns : n < ss.length), rs[n] = ss[n]) := by
    intro n ih
    cases n with
    | zero =>
      have h0 : cyclePerm rs 0 = cyclePerm ss 0 := congrFun (congrArg DFunLike.coe heq) 0
      constructor
      · constructor
        · intro hr0
          refine Classical.byContradiction fun hs0 => ?_
          have hs_nil : ss = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hne_r : rs ≠ [] := fun h => by rw [h] at hr0; simp at hr0
          rw [cyclePerm_apply_zero hrs hne_r, hs_nil] at h0
          have h1 : cyclePerm ([] : List (Nonzero V)) 0 = 0 := by
            simp [cyclePerm]
          rw [h1] at h0
          exact (rs[0]'hr0).property h0
        · intro hs0
          refine Classical.byContradiction fun hr0 => ?_
          have hr_nil : rs = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hne_s : ss ≠ [] := fun h => by rw [h] at hs0; simp at hs0
          rw [cyclePerm_apply_zero hss hne_s, hr_nil] at h0
          have h1 : cyclePerm ([] : List (Nonzero V)) 0 = 0 := by
            simp [cyclePerm]
          rw [h1] at h0
          exact (ss[0]'hs0).property h0.symm
      · intro hnr hns
        have hne_r : rs ≠ [] := fun h => by rw [h] at hnr; simp at hnr
        have hne_s : ss ≠ [] := fun h => by rw [h] at hns; simp at hns
        rw [cyclePerm_apply_zero hrs hne_r, cyclePerm_apply_zero hss hne_s] at h0
        exact Subtype.ext h0
    | succ m =>
      have hiff_m := (ih m (Nat.lt_succ_self m)).1
      by_cases hmr : m < rs.length
      · have hms : m < ss.length := hiff_m.mp hmr
        have hprev : rs[m] = ss[m] := (ih m (Nat.lt_succ_self m)).2 hmr hms
        have hT : cyclePerm rs (rs[m]).val = cyclePerm ss (ss[m]).val := by
          rw [heq, hprev]
        have hne_r : rs ≠ [] := fun h => by rw [h] at hmr; simp at hmr
        have hne_s : ss ≠ [] := fun h => by rw [h] at hms; simp at hms
        constructor
        · constructor
          · intro hmr1
            refine Classical.byContradiction fun hms1 => ?_
            have hms_last : m = ss.length - 1 := by omega
            rw [cyclePerm_apply_getElem_lt hrs hmr1] at hT
            have hTs : cyclePerm ss (ss[m]).val = 0 := by
              have := cyclePerm_apply_last hss hne_s
              simpa [hms_last] using this
            rw [hTs] at hT
            exact (rs[m + 1]'hmr1).property hT
          · intro hms1
            refine Classical.byContradiction fun hmr1 => ?_
            have hmr_last : m = rs.length - 1 := by omega
            rw [cyclePerm_apply_getElem_lt hss hms1] at hT
            have hTr : cyclePerm rs (rs[m]).val = 0 := by
              have := cyclePerm_apply_last hrs hne_r
              simpa [hmr_last] using this
            rw [hTr] at hT
            exact (ss[m + 1]'hms1).property hT.symm
        · intro hnr hns
          rw [cyclePerm_apply_getElem_lt hrs hnr, cyclePerm_apply_getElem_lt hss hns] at hT
          exact Subtype.ext hT
      · have hms : ¬ m < ss.length := fun h => hmr (hiff_m.mpr h)
        constructor
        · constructor <;> intro h <;> omega
        · intro hnr _; omega
  -- Strong induction gives ∀ n, (n < rs.length ↔ n < ss.length) ∧ (∀ hnr hns, rs[n] = ss[n])
  have hall : ∀ n : ℕ,
      (n < rs.length ↔ n < ss.length) ∧
      (∀ (hnr : n < rs.length) (hns : n < ss.length), rs[n] = ss[n]) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ k ih =>
      exact hstep k (fun i hi => ih i hi)
  have hlen : rs.length = ss.length := by
    refine Classical.byContradiction fun hne => ?_
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := (hall rs.length).1.mpr hlt; omega
    · have := (hall ss.length).1.mp hlt; omega
  exact List.ext_getElem hlen (fun i h1 h2 => (hall i).2 h1 h2)

end CycleInjectivity

section Proposition35

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V] [DecidableEq V]

/-- **Proposition 3.5 (Uniqueness of Semilinear Shifted-Cycle Maps)**:
    If `L₁ ∘ C_{rs} = L₂ ∘ C_{ss}` on `X = V \ {0}` with `L₁, L₂ ∈ ΓL(d, q)`, `rs, ss` nodup,
    and `2 * (rs.length + ss.length + 1) < |V|` (i.e. `q^d > 2(k + ℓ + 1)`), then
    `rs = ss`, `L₁.toEquiv = L₂.toEquiv`, and `L₁.aut = L₂.aut`. -/
theorem uniqueness_semilinear_shiftedCycle
    (L₁ L₂ : SemilinearAuto K V)
    {rs ss : List (Nonzero V)} (hrs : rs.Nodup) (hss : ss.Nodup)
    (hbound : 2 * (rs.length + ss.length + 1) < Fintype.card V)
    (heq : ∀ x : Nonzero V,
      L₁.toEquiv (shiftedCycleV rs x.val) = L₂.toEquiv (shiftedCycleV ss x.val)) :
    rs = ss ∧
    (∀ x : V, L₁.toEquiv x = L₂.toEquiv x) ∧
    L₁.aut = L₂.aut := by
  let r₁ : V := match rs with | [] => 0 | r :: _ => r.val
  let s₁ : V := match ss with | [] => 0 | s :: _ => s.val
  have hshift_r : ∀ x : V, shiftedCycleV rs x = cyclePerm rs x - r₁ := by
    cases rs with
    | nil => intro x; simp [shiftedCycleV, cyclePerm, r₁]
    | cons r rest => intro x; rfl
  have hshift_s : ∀ x : V, shiftedCycleV ss x = cyclePerm ss x - s₁ := by
    cases ss with
    | nil => intro x; simp [shiftedCycleV, cyclePerm, s₁]
    | cons s rest => intro x; rfl
  -- Define Δ(x) = L₁(x) - L₂(x) and c₀ = L₁(r₁) - L₂(s₁)
  let Δ : V →+ V := L₁.toEquiv.toAddMonoidHom - L₂.toEquiv.toAddMonoidHom
  let c₀ : V := L₁.toEquiv r₁ - L₂.toEquiv s₁
  -- Bad set E = {0} ∪ rs ∪ ss has card ≤ rs.length + ss.length + 1
  let E : Finset V := insert 0 ((rs.map Subtype.val).toFinset ∪ (ss.map Subtype.val).toFinset)
  have hE_card : E.card ≤ rs.length + ss.length + 1 := by
    calc E.card
        ≤ ((rs.map Subtype.val).toFinset ∪ (ss.map Subtype.val).toFinset).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (rs.map Subtype.val).toFinset.card + (ss.map Subtype.val).toFinset.card + 1 := by
          have := Finset.card_union_le (rs.map Subtype.val).toFinset (ss.map Subtype.val).toFinset
          omega
      _ ≤ (rs.map Subtype.val).length + (ss.map Subtype.val).length + 1 := by
          have h1 := List.toFinset_card_le (rs.map Subtype.val)
          have h2 := List.toFinset_card_le (ss.map Subtype.val)
          omega
      _ = rs.length + ss.length + 1 := by simp
  -- Every x ∉ E satisfies Δ x = c₀
  have hsub : Finset.univ \ E ⊆ Finset.univ.filter (fun x : V => Δ x = c₀) := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, E, Finset.mem_insert,
      Finset.mem_union, List.mem_toFinset, List.mem_map, not_or, not_exists, not_and] at hx
    rcases hx with ⟨hx0, hxr, hxs⟩
    have hxr' : ∀ r ∈ rs, x ≠ r.val := fun r hr h => hxr r hr h.symm
    have hxs' : ∀ s ∈ ss, x ≠ s.val := fun s hs h => hxs s hs h.symm
    have h1 := heq ⟨x, hx0⟩
    rw [hshift_r, hshift_s, cyclePerm_apply_of_not_mem hx0 hxr',
      cyclePerm_apply_of_not_mem hx0 hxs', map_sub, map_sub] at h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Δ, c₀, AddMonoidHom.sub_apply,
      AddEquiv.coe_toAddMonoidHom]
    exact sub_eq_sub_iff_sub_eq_sub.mp h1
  have hcard_gt : Fintype.card V < 2 * (Finset.univ.filter (fun x : V => Δ x = c₀)).card := by
    have h1 : (Finset.univ \ E).card ≤ (Finset.univ.filter (fun x : V => Δ x = c₀)).card :=
      Finset.card_le_card hsub
    have h2 : (Finset.univ \ E).card = Fintype.card V - E.card := by
      rw [Finset.card_sdiff (Finset.subset_univ E), Finset.card_univ]
    omega
  obtain ⟨hΔ0, hc₀⟩ := addMonoidHom_eq_zero_of_card_eq_const_gt_half Δ c₀ hcard_gt
  have hL_eq : ∀ x : V, L₁.toEquiv x = L₂.toEquiv x := by
    intro x
    have := hΔ0 x
    simp only [Δ, AddMonoidHom.sub_apply, AddEquiv.coe_toAddMonoidHom, sub_eq_zero] at this
    exact this
  have hr1_eq : r₁ = s₁ := by
    have h1 : L₁.toEquiv r₁ = L₂.toEquiv s₁ := sub_eq_zero.mp hc₀
    rw [← hL_eq s₁] at h1
    exact L₁.toEquiv.injective h1
  have hcycle_eq : cyclePerm rs = cyclePerm ss := by
    ext x
    by_cases hx0 : x = 0
    · subst hx0
      cases rs with
      | nil =>
        cases ss with
        | nil => rfl
        | cons s rest =>
          exfalso; exact s.property hr1_eq.symm
      | cons r rest =>
        cases ss with
        | nil =>
          exfalso; exact r.property hr1_eq
        | cons s rest' =>
          rw [cyclePerm_apply_zero hrs (by simp), cyclePerm_apply_zero hss (by simp)]
          exact hr1_eq
    · have h1 := heq ⟨x, hx0⟩
      rw [hL_eq] at h1
      have h2 := L₂.toEquiv.injective h1
      rw [hshift_r, hshift_s, hr1_eq] at h2
      exact sub_left_inj.mp h2
  have hrs_eq : rs = ss := eq_of_cyclePerm_eq hrs hss hcycle_eq
  -- Deduce L₁.aut = L₂.aut using any nonzero vector v ∈ V (exists since |V| > 2)
  have haut_eq : L₁.aut = L₂.aut := by
    have hV_gt1 : 1 < Fintype.card V := by omega
    obtain ⟨v, hv⟩ := Fintype.exists_ne_of_one_lt_card hV_gt1 (0 : V)
    have hLv : L₁.toEquiv v ≠ 0 := by
      intro h0
      exact hv (L₁.toEquiv.injective (h0.trans (map_zero L₁.toEquiv).symm))
    ext c
    have h1 : L₁.toEquiv (c • v) = L₂.toEquiv (c • v) := hL_eq (c • v)
    rw [L₁.map_smul', L₂.map_smul', ← hL_eq v] at h1
    have hsub : (L₁.aut c - L₂.aut c) • L₁.toEquiv v = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact h1
    rcases smul_eq_zero.mp hsub with hc | hv0
    · exact sub_eq_zero.mp hc
    · exact absurd hv0 hLv
  exact ⟨hrs_eq, hL_eq, haut_eq⟩

/-- Arithmetic verification that `2 * (k + ℓ + 1) < q^d` holds for all `k, ℓ ≤ d` when
    `q ≥ 3, d ≥ 3` or `q = 2, d ≥ 5`, and for all `k + ℓ ≤ 6` when `q = 2, d = 4`. -/
lemma uniqueness_bound_of_params {q d k ℓ : ℕ}
    (h : (3 ≤ q ∧ 3 ≤ d ∧ k ≤ d ∧ ℓ ≤ d) ∨
         (q = 2 ∧ 5 ≤ d ∧ k ≤ d ∧ ℓ ≤ d) ∨
         (q = 2 ∧ d = 4 ∧ k + ℓ ≤ 6)) :
    2 * (k + ℓ + 1) < q ^ d := by
  rcases h with ⟨hq, hd, hk, hℓ⟩ | ⟨hq, hd, hk, hℓ⟩ | ⟨hq, hd, hkl⟩
  · -- Prove 4 * d + 2 < 3 ^ d for d ≥ 3 by induction
    have h3 : ∀ n : ℕ, 3 ≤ n → 4 * n + 2 < 3 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        rw [pow_succ']
        omega
    have hpow : 3 ^ d ≤ q ^ d := Nat.pow_le_pow_left hq d
    have := h3 d hd
    omega
  · -- Prove 4 * d + 2 < 2 ^ d for d ≥ 5 by induction
    rw [hq]
    have h2 : ∀ n : ℕ, 5 ≤ n → 4 * n + 2 < 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        rw [pow_succ']
        omega
    have := h2 d hd
    omega
  · rw [hq, hd]
    norm_num
    omega

end Proposition35

end AffineRigidity
