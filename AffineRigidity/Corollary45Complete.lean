import AffineRigidity.MainRigidity

set_option linter.unusedSectionVars false

/-!
# Phase 5 — Corollary 4.5 Necessity Constructions & Exact Attainment at `n = B(d, q)`

Completes Corollary 4.5 of `Affine_Rigidity_v2_1.pdf` by constructing explicit non-semilinear
unflipped block-family isomorphisms for every failure mode of Corollary 4.5(1) and proving
exact attainment at the worst-case density threshold `n = B(d, q)` for every admissible `(K, V)`:

1. `transportPresentationByPartition`: packages any zero-fixing partition-preserving bijection
   `Ψ` on a nonempty direction set `dirs` as an actual unflipped `BlockIso A B` (`A.dirs = dirs`).
2. `nonrigid_of_rank_deficient`: rank-deficient `r < d` ⇒ non-semilinear unflipped `BlockIso`
   via a transposition inside a **nonzero** coset `x₀ + R₀` (works uniformly in all
   characteristics, including `char = 2` and `|R₀| = 2`).
3. `nonrigid_of_coloop_card_ge_five`: `q ≥ 5` with a coloop (`r_m = 1` component) ⇒ non-additive
   (hence non-semilinear) unflipped `BlockIso` via a nonzero transposition on the coloop coordinate.
4. `nonrigid_of_disconnected_nonprime`: nonprime `q` (including `q = 4`) with `t ≥ 2` components ⇒
   non-semilinear unflipped `BlockIso` mixing Frobenius `x ↦ x^p` and `id` across components.
5. `nonrigid_of_proper_compField`: connected full-rank `dirs` with proper component field
   `E = S.compField c < ⊤` and `(q, |E|) ≠ (4, 2)` ⇒ non-semilinear unflipped `BlockIso` via an
   `E`-linear automorphism of `K` fixing `1` that is not a field automorphism.
6. `unflipped_threshold_attainment`: for every admissible `(K, V)`, exhibits valid presentations
   `A, B` and an unflipped `Φ : BlockIso A B` with `A.dirs.card = unflippedThreshold d q` and
   `¬ ∃ L : SemilinearAuto K V, IsSemilinearMap Φ L`.
-/

namespace AffineRigidity

open scoped Classical

section TransportHelper

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V] [DecidableEq V]

/-- Helper: every direction `d` admits at least one admissible refill `t : Nonzero V` (`d.rep t ≠ 0`). -/
lemma exists_admissible_refill (d : Direction K V) :
    ∃ t : Nonzero V, d.rep t.val ≠ 0 := by
  have hne : d.rep ≠ 0 := d.rep_nonzero
  obtain ⟨x, hx⟩ : ∃ x : V, d.rep x ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hne
    ext x
    exact hall x
  have hx0 : x ≠ 0 := fun h0 => hx (by rw [h0, map_zero])
  exact ⟨⟨x, hx0⟩, hx⟩

/-- Packages any zero-fixing partition-preserving bijection `Ψ` on a nonempty direction set `dirs`
    as an actual unflipped `BlockIso A B` with `A.dirs = dirs`, `B.dirs = dirs'`, and point map
    `(Φ.toEquiv x).val = Ψ x.val`. -/
theorem transportPresentationByPartition (hAdm : Admissible K V)
    {dirs dirs' : Finset (Direction K V)} (hne : dirs.Nonempty)
    {Ψ : Equiv.Perm V} {ρ : Direction K V → Direction K V}
    (hpres : PreservesHyperplanePartitions Ψ dirs dirs' ρ) :
    ∃ (A B : Presentation K V) (Φ : BlockIso A B),
      A.dirs = dirs ∧ B.dirs = dirs' ∧ Φ.IsUnflippedIso ∧
      (∀ x : Nonzero V, (Φ.toEquiv x).val = Ψ x.val) := by
  let refA : Direction K V → Nonzero V := fun d => Classical.choose (exists_admissible_refill d)
  have hrefA_adm : ∀ d ∈ dirs, d.rep (refA d).val ≠ 0 :=
    fun d _ => Classical.choose_spec (exists_admissible_refill d)
  let A : Presentation K V :=
    { dirs := dirs
      dirs_nonempty := hne
      refill := refA
      refill_admissible := hrefA_adm }
  have hne' : dirs'.Nonempty := by
    obtain ⟨d, hd⟩ := hne
    exact ⟨ρ d, hpres.2.1.1 hd⟩
  let ΨX := restrictNonzero Ψ hpres.1
  let refB : Direction K V → Nonzero V := fun d' =>
    if hd' : d' ∈ dirs' then
      ΨX (refA (Classical.choose (hpres.2.1.2.2 hd')))
    else Classical.choose (exists_admissible_refill d')
  have hrefB_eq : ∀ d ∈ dirs, refB (ρ d) = ΨX (refA d) := by
    intro d hd
    have hd' : ρ d ∈ dirs' := hpres.2.1.1 hd
    simp only [refB, dif_pos hd']
    have hspec := Classical.choose_spec (hpres.2.1.2.2 hd')
    have heq : Classical.choose (hpres.2.1.2.2 hd') = d :=
      hpres.2.1.2.1 hspec.1 hd hspec.2
    rw [heq]
  have hrefB_adm : ∀ d' ∈ dirs', d'.rep (refB d').val ≠ 0 := by
    intro d' hd'
    obtain ⟨d, hd, rfl⟩ := hpres.2.1.2.2 hd'
    rw [hrefB_eq d hd]
    obtain ⟨u, hu0, heval⟩ := hpres.2.2 d hd
    change (ρ d).rep (Ψ (refA d).val) ≠ 0
    rw [heval]
    exact fun h => hrefA_adm d hd (u.injective (h.trans hu0.symm))
  let B : Presentation K V :=
    { dirs := dirs'
      dirs_nonempty := hne'
      refill := refB
      refill_admissible := hrefB_adm }
  have href_map : ∀ d ∈ A.dirs, Ψ (A.refill d).val = (B.refill (ρ d)).val := by
    intro d hd
    change Ψ (refA d).val = (refB (ρ d)).val
    rw [hrefB_eq d hd]
    rfl
  let Φ := mkUnflippedBlockIso hAdm (A := A) (B := B) Ψ ρ hpres href_map
  refine ⟨A, B, Φ, rfl, rfl, mkUnflippedBlockIso_isUnflipped hAdm Ψ ρ hpres href_map, fun x => rfl⟩

/-- If `Ψ : Equiv.Perm V` fixes `0` and is not semilinear on `V`, then any `BlockIso Φ` agreeing
    with `Ψ` on `Nonzero V` satisfies `¬ ∃ L : SemilinearAuto K V, IsSemilinearMap Φ L`. -/
lemma not_isSemilinearMap_of_not_semilinear {A B : Presentation K V} {Φ : BlockIso A B}
    {Ψ : Equiv.Perm V} (hΨ0 : Ψ 0 = 0)
    (hagree : ∀ x : Nonzero V, (Φ.toEquiv x).val = Ψ x.val)
    (hnot : ¬ ∃ L : SemilinearAuto K V, ∀ x : V, Ψ x = L.toEquiv x) :
    ¬ ∃ L : SemilinearAuto K V, IsSemilinearMap Φ L := by
  rintro ⟨L, hL⟩
  apply hnot
  refine ⟨L, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx; rw [hΨ0, map_zero]
  · exact (hagree ⟨x, hx⟩).symm.trans (hL ⟨x, hx⟩)

end TransportHelper

section NecessityConstructions

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V] [DecidableEq V]

/-- **Phase 5.1 (Necessity — Rank-Deficient Direction Sets `r < d`)**:
    Whenever `dirs` is nonempty with `finrank K (spanDirs dirs) < finrank K V` in the admissible
    regime, swapping `x₀` and `x₀ + v` inside a **nonzero** coset `x₀ + R₀` (`x₀ ∉ R₀`,
    `v ∈ R₀ \ {0}`) preserves every hyperplane partition (and fixes `0`) yet is not additive
    (hence not semilinear), uniformly in all characteristics including `char = 2` and `|R₀| = 2`. -/
theorem nonrigid_of_rank_deficient (hAdm : Admissible K V)
    {dirs : Finset (Direction K V)} (hne : dirs.Nonempty)
    (hr_lt : Module.finrank K (spanDirs dirs) < Module.finrank K V) :
    ∃ (A B : Presentation K V) (Φ : BlockIso A B),
      A.dirs = dirs ∧ B.dirs = dirs ∧ Φ.IsUnflippedIso ∧
      ¬ ∃ L : SemilinearAuto K V, IsSemilinearMap Φ L := by
  -- Step 1: R₀ = radical dirs has positive dimension d - r ≥ 1, so ∃ v ∈ R₀, v ≠ 0
  have hR0_pos : 0 < Module.finrank K (radical dirs) := by
    have hadd := Submodule.finrank_quotient_add_finrank (radical dirs)
    rw [finrank_quot_radical_eq] at hadd
    omega
  obtain ⟨⟨v, hvR⟩, hv0⟩ : ∃ v : radical dirs, v.val ≠ 0 := by
    have hne_bot : radical dirs ≠ ⊥ := fun h => by rw [h, finrank_bot] at hR0_pos; omega
    obtain ⟨v, hvR, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    exact ⟨⟨v, hvR⟩, hv0⟩
  -- Step 2: dirs is nonempty, so ∃ x₀ ∉ R₀
  have ⟨d₀, hd₀⟩ := hne
  obtain ⟨x₀_nz, hx₀_ne⟩ := exists_admissible_refill d₀
  let x₀ : V := x₀_nz.val
  have hx₀_notR : x₀ ∉ radical dirs := fun h => hx₀_ne (mem_radical_iff.mp h d₀ hd₀)
  have hx₀_ne0 : x₀ ≠ 0 := x₀_nz.property
  have hx₀v_ne0 : x₀ + v ≠ 0 := fun h => by
    apply hx₀_notR
    have : x₀ = -v := eq_neg_of_add_eq_zero_left h
    rw [this]
    exact (radical dirs).neg_mem hvR
  -- Step 3: Define Ψ = Equiv.swap x₀ (x₀ + v) inside the NONZERO coset x₀ + R₀
  let Ψ : Equiv.Perm V := Equiv.swap x₀ (x₀ + v)
  have hΨ0 : Ψ 0 = 0 := Equiv.swap_apply_of_ne_of_ne hx₀_ne0.symm hx₀v_ne0.symm
  have hpres : PreservesHyperplanePartitions Ψ dirs dirs id := by
    refine ⟨hΨ0, Set.bijOn_id _, fun d hd => ⟨Equiv.refl K, rfl, fun x => ?_⟩⟩
    simp only [id, Equiv.refl_apply, Ψ]
    have hdv : d.rep v = 0 := mem_radical_iff.mp hvR d hd
    by_cases hx1 : x = x₀
    · subst hx1; rw [Equiv.swap_apply_left, map_add, hdv, add_zero]
    · by_cases hx2 : x = x₀ + v
      · subst hx2; rw [Equiv.swap_apply_right, map_add, hdv, add_zero]
      · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
  -- Step 4: Ψ is NOT additive (hence NOT semilinear) — pick y ∉ {0, v, x₀, x₀ + v} (|V| ≥ 16 > 4)!
  have hnot_semi : ¬ ∃ L : SemilinearAuto K V, ∀ x : V, Ψ x = L.toEquiv x := by
    rintro ⟨L, hL⟩
    have hcardV : 5 ≤ Fintype.card V := by
      rw [Module.card_eq_pow_finrank (K := K) (V := V)]
      rcases hAdm with ⟨hq3, hd3⟩ | ⟨hq2, hd4⟩
      · calc 5 ≤ 3 ^ 3 := by norm_num
          _ ≤ Fintype.card K ^ Module.finrank K V :=
            (Nat.pow_le_pow_left hq3 3).trans (Nat.pow_le_pow_right (by omega) hd3)
      · rw [hq2]
        calc 5 ≤ 2 ^ 4 := by norm_num
          _ ≤ 2 ^ Module.finrank K V := Nat.pow_le_pow_right (by norm_num) hd4
    let forb : Finset V := {0, v, x₀, x₀ + v}
    have hforb_le : forb.card ≤ 4 := by
      change ({0, v, x₀, x₀ + v} : Finset V).card ≤ 4
      calc ({0, v, x₀, x₀ + v} : Finset V).card ≤ 1 + ({v, x₀, x₀ + v} : Finset V).card := by
            have := Finset.card_insert_le 0 ({v, x₀, x₀ + v} : Finset V); omega
        _ ≤ 1 + (1 + ({x₀, x₀ + v} : Finset V).card) := by
            have := Finset.card_insert_le v ({x₀, x₀ + v} : Finset V); omega
        _ ≤ 1 + (1 + (1 + ({x₀ + v} : Finset V).card)) := by
            have := Finset.card_insert_le x₀ ({x₀ + v} : Finset V); omega
        _ = 4 := by simp
    have hne_univ : forb ≠ Finset.univ := fun h => by
      have := congrArg Finset.card h; simp [Finset.card_univ] at this; omega
    obtain ⟨y, hy⟩ : ∃ y : V, y ∉ forb := by
      refine Classical.byContradiction fun hall => ?_
      push_neg at hall
      exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
    simp only [forb, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    have hΨy : Ψ y = y := Equiv.swap_apply_of_ne_of_ne hy.2.2.1 hy.2.2.2
    have hxy_ne1 : x₀ + y ≠ x₀ := fun h => hy.1 (add_left_cancel (h.trans (add_zero x₀).symm))
    have hxy_ne2 : x₀ + y ≠ x₀ + v := fun h => hy.2.1 (add_left_cancel h)
    have hΨxy : Ψ (x₀ + y) = x₀ + y := Equiv.swap_apply_of_ne_of_ne hxy_ne1 hxy_ne2
    have hΨx0 : Ψ x₀ = x₀ + v := Equiv.swap_apply_left x₀ (x₀ + v)
    have hadd : x₀ + y = (x₀ + v) + y := by
      calc x₀ + y = Ψ (x₀ + y) := hΨxy.symm
        _ = L.toEquiv (x₀ + y) := hL (x₀ + y)
        _ = L.toEquiv x₀ + L.toEquiv y := map_add L.toEquiv x₀ y
        _ = Ψ x₀ + Ψ y := by rw [← hL x₀, ← hL y]
        _ = (x₀ + v) + y := by rw [hΨx0, hΨy]
    have hv_zero : v = 0 := by
      have h1 : x₀ + 0 = x₀ + v := by
        have := add_right_cancel hadd
        simpa using this
      exact (add_left_cancel h1).symm
    exact hv0 hv_zero
  obtain ⟨A, B, Φ, hA, hB, hunf, hagree⟩ := transportPresentationByPartition hAdm hne hpres
  exact ⟨A, B, Φ, hA, hB, hunf, not_isSemilinearMap_of_not_semilinear hΨ0 hagree hnot_semi⟩

/-- Helper: when `5 ≤ Fintype.card K`, there exists a zero-fixing permutation `g : Equiv.Perm K`
    that is NOT additive (any transposition `Equiv.swap a b` on two distinct nonzero elements). -/
lemma exists_nonadditive_perm_of_card_ge_five (hq5 : 5 ≤ Fintype.card K) :
    ∃ g : Equiv.Perm K, g 0 = 0 ∧ ¬ ∀ x y : K, g (x + y) = g x + g y := by
  -- Pick distinct a, b ∈ K \ {0} (at least 4 nonzero elements exist)
  have hne_univ : ({(0 : K), 1} : Finset K) ≠ Finset.univ := fun h => by
    have := congrArg Finset.card h
    rw [Finset.card_pair (Ne.symm one_ne_zero), Finset.card_univ] at this
    omega
  obtain ⟨a, ha⟩ : ∃ a : K, a ∉ ({(0 : K), 1} : Finset K) := by
    by_contra hall; push_neg at hall
    exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  let g : Equiv.Perm K := Equiv.swap (1 : K) a
  have hg0 : g 0 = 0 := Equiv.swap_apply_of_ne_of_ne (Ne.symm one_ne_zero) (Ne.symm ha.1)
  refine ⟨g, hg0, ?_⟩
  intro hadd
  -- Fix(g) = {x | g x = x} would be an additive subgroup of K of cardinality q - 2!
  let H : AddSubgroup K :=
    { carrier := { x : K | g x = x }
      zero_mem' := hg0
      add_mem' := fun {x y} hx hy => by show g (x + y) = x + y; rw [hadd, hx, hy]
      neg_mem' := fun {x} hx => by
        show g (-x) = -x
        have h0 : g (-x) + g x = 0 := by rw [← hadd, neg_add_cancel, hg0]
        rw [hx] at h0
        exact eq_neg_of_add_eq_zero_left h0 }
  have hH_eq : Finset.univ.filter (fun x : K => x ∈ H) = (Finset.univ.erase (1 : K)).erase a := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, H,
      AddSubgroup.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq, g]
    constructor
    · intro hgx
      refine ⟨fun h => ?_, fun h => ?_, trivial⟩
      · subst h; rw [Equiv.swap_apply_right] at hgx; exact ha.2 hgx.symm
      · subst h; rw [Equiv.swap_apply_left] at hgx; exact ha.2 hgx
    · rintro ⟨hxa, hx1, _⟩
      exact Equiv.swap_apply_of_ne_of_ne hx1 hxa
  have hcardH : Fintype.card H = Fintype.card K - 2 := by
    rw [Fintype.card_subtype, hH_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha.2, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  have hdvd : (Fintype.card K - 2) ∣ Fintype.card K := by
    refine ⟨H.index, ?_⟩
    have h := AddSubgroup.card_mul_index H
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcardH] at h
    exact h.symm
  have hdvd2 : (Fintype.card K - 2) ∣ 2 := by
    rcases hdvd with ⟨k, hk⟩
    have hk0 : k ≠ 0 := fun h => by rw [h, mul_zero] at hk; omega
    have hk1 : k ≠ 1 := fun h => by rw [h, mul_one] at hk; omega
    have hk_ge2 : 2 ≤ k := by omega
    have : 2 * (Fintype.card K - 2) ≤ Fintype.card K := by
      calc 2 * (Fintype.card K - 2) ≤ k * (Fintype.card K - 2) := Nat.mul_le_mul_right _ hk_ge2
        _ = (Fintype.card K - 2) * k := mul_comm _ _
        _ = Fintype.card K := hk.symm
    omega
  have hle2 := Nat.le_of_dvd (by norm_num) hdvd2
  omega

/-- **Phase 5.2 (Necessity — Coloop with `q ≥ 5`)**:
    Whenever `5 ≤ Fintype.card K`, `r = d`, and `supportGraph` has a coloop (a singleton
    connected component `{i₀}`), applying a non-additive zero-fixing permutation on coordinate `i₀`
    and `id` on all other coordinates produces a non-semilinear unflipped `BlockIso`. -/
theorem nonrigid_of_coloop_card_ge_five (hAdm : Admissible K V)
    (hq5 : 5 ≤ Fintype.card K)
    {dirs : Finset (Direction K V)} (hne : dirs.Nonempty) {r : ℕ}
    {B : Fin r → Direction K V} {hB : ∀ i, B i ∈ dirs}
    {hli : LinearIndependent K (fun i => (B i).rep)}
    {hspan : Submodule.span K (Set.range (fun i => (B i).rep)) = spanDirs dirs}
    (S : AdaptedSystem B hB hli hspan)
    (hr_full : r = Module.finrank K V)
    (i₀ : Fin r)
    (hcoloop : ∀ j : Fin r,
      (supportGraph B hli hspan).connectedComponentMk j =
        (supportGraph B hli hspan).connectedComponentMk i₀ → j = i₀) :
    ∃ (A B' : Presentation K V) (Φ : BlockIso A B'),
      A.dirs = dirs ∧ B'.dirs = dirs ∧ Φ.IsUnflippedIso ∧
      ¬ ∃ L : SemilinearAuto K V, IsSemilinearMap Φ L := by
  let G := supportGraph B hli hspan
  let c₀ := G.connectedComponentMk i₀
  obtain ⟨g₀, hg₀0, hg₀_notadd⟩ := exists_nonadditive_perm_of_card_ge_five (K := K) hq5
  let gComp : G.ConnectedComponent → Equiv.Perm K := fun c => if c = c₀ then g₀ else Equiv.refl K
  have hR0 : radical dirs = ⊥ := by
    have hadd := Submodule.finrank_quotient_add_finrank (radical dirs)
    have hq_dim : Module.finrank K (V ⧸ radical dirs) = Module.finrank K V := by
      rw [S.quotEquiv.finrank_eq, Module.finrank_fin_fun, hr_full]
    have h0 : Module.finrank K (radical dirs) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp h0
  let αV : V ≃ₗ[K] (Fin r → K) := (Submodule.quotEquivOfEqBot (radical dirs) hR0).symm.trans S.quotEquiv
  let Ψ : Equiv.Perm V :=
    (αV.toEquiv.trans (Equiv.piCongrRight fun i => gComp (G.connectedComponentMk i))).trans αV.toEquiv.symm
  have hΨ0 : Ψ 0 = 0 := by
    have hmap : ∀ i, gComp (G.connectedComponentMk i) 0 = 0 := fun i => by
      by_cases hc : G.connectedComponentMk i = c₀ <;> simp [gComp, hc, hg₀0]
    have h1 : (Equiv.piCongrRight fun i => gComp (G.connectedComponentMk i)) (αV 0) = 0 := by
      ext i; simp [hmap i]
    change αV.symm ((Equiv.piCongrRight fun i => gComp (G.connectedComponentMk i)) (αV 0)) = 0
    rw [h1, map_zero]
  -- Prove PreservesHyperplanePartitions Ψ dirs dirs id directly!
  have hpres : PreservesHyperplanePartitions Ψ dirs dirs id := by
    refine ⟨hΨ0, Set.bijOn_id _, fun d hd => ?_⟩
    obtain ⟨j₀, hj₀⟩ := (support_nonempty_and_connected B hli hspan d hd).1
    let c := G.connectedComponentMk j₀
    have hsupp_c : ∀ i : Fin r, S.coord d hd i ≠ 0 → G.connectedComponentMk i = c := fun i hi =>
      SimpleGraph.ConnectedComponent.sound
        ((support_nonempty_and_connected B hli hspan d hd).2 i j₀
          (fun h0 => hi (by simp [AdaptedSystem.coord, h0])) hj₀)
    by_cases hc : c = c₀
    · -- d is supported exclusively on the coloop i₀!
      have honly : ∀ i : Fin r, i ≠ i₀ → S.coord d hd i = 0 := by
        intro i hi
        by_contra hne0
        exact hi (hcoloop i ((hsupp_c i hne0).trans hc))
      have ha₀ : S.coord d hd i₀ ≠ 0 := by
        have : j₀ = i₀ := hcoloop j₀ hc
        subst this
        exact mul_ne_zero (inv_ne_zero (Units.ne_zero _)) hj₀
      let u : Equiv.Perm K :=
        ((Equiv.mulLeft₀ (S.coord d hd i₀)⁻¹ (inv_ne_zero ha₀)).trans g₀).trans
          (Equiv.mulLeft₀ (S.coord d hd i₀) ha₀)
      refine ⟨u, by simp [u, hg₀0], fun x => ?_⟩
      simp only [id]
      rw [S.rep_eq_sum d hd (Ψ x), S.rep_eq_sum d hd x,
        Finset.sum_eq_single i₀ (fun i _ hi => by rw [honly i hi, zero_mul]) (fun h => absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single i₀ (fun i _ hi => by rw [honly i hi, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
      have hαΨ : S.quotEquiv (Submodule.Quotient.mk (Ψ x)) i₀ =
          g₀ (S.quotEquiv (Submodule.Quotient.mk x) i₀) := by
        change (αV (Ψ x)) i₀ = g₀ ((αV x) i₀)
        simp [Ψ, gComp, c₀, SimpleGraph.Reachable.refl]
      rw [hαΨ]
      simp only [u, Equiv.trans_apply, Equiv.mulLeft₀_apply]
      rw [← mul_assoc, inv_mul_cancel₀ ha₀, one_mul]
    · -- d is supported on a component c ≠ c₀, where Ψ acts as identity!
      refine ⟨Equiv.refl K, rfl, fun x => ?_⟩
      simp only [id, Equiv.refl_apply]
      rw [S.rep_eq_sum d hd (Ψ x), S.rep_eq_sum d hd x]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hai : S.coord d hd i = 0
      · rw [hai, zero_mul, zero_mul]
      · have hic : G.connectedComponentMk i ≠ c₀ := by rw [hsupp_c i hai]; exact hc
        have hαΨ : S.quotEquiv (Submodule.Quotient.mk (Ψ x)) i = S.quotEquiv (Submodule.Quotient.mk x) i := by
          change (αV (Ψ x)) i = (αV x) i
          simp [Ψ, gComp, hic]
        rw [hαΨ]
  -- Ψ is NOT additive (hence NOT semilinear) because on coordinate i₀ it equals g₀
  have hnot_semi : ¬ ∃ L : SemilinearAuto K V, ∀ x : V, Ψ x = L.toEquiv x := by
    rintro ⟨L, hL⟩
    apply hg₀_notadd
    intro x y
    let vx : V := αV.symm (Pi.single i₀ x : Fin r → K)
    let vy : V := αV.symm (Pi.single i₀ y : Fin r → K)
    have hadd : Ψ (vx + vy) = Ψ vx + Ψ vy := by
      rw [hL (vx + vy), map_add, ← hL vx, ← hL vy]
    have h1 := congrArg (fun z => (αV z) i₀) hadd
    simp only [map_add, Pi.add_apply] at h1
    have hα_act : ∀ z : V, (αV (Ψ z)) i₀ = g₀ ((αV z) i₀) := fun z => by
      simp [Ψ, gComp, c₀, SimpleGraph.Reachable.refl]
    rw [hα_act (vx + vy), hα_act vx, hα_act vy, map_add, Pi.add_apply] at h1
    simpa [vx, vy] using h1
  obtain ⟨A, B', Φ, hA, hB', hunf, hagree⟩ := transportPresentationByPartition hAdm hne hpres
  exact ⟨A, B', Φ, hA, hB', hunf, not_isSemilinearMap_of_not_semilinear hΨ0 hagree hnot_semi⟩

/-- Helper: every nonprime finite field `K` (`¬ Nat.Prime (Fintype.card K)`) admits a nontrivial
    field automorphism `σ : K ≃+* K` (`σ ≠ RingEquiv.refl K`), namely Frobenius `x ↦ x ^ ringChar K`. -/
lemma exists_nontrivial_aut_of_not_prime (hnp : ¬ Nat.Prime (Fintype.card K)) :
    ∃ σ : K ≃+* K, ∃ a : K, σ a ≠ a := by
  let p := ringChar K
  haveI : CharP K p := ringChar.charP K
  have hp_ne0 : p ≠ 0 := CharP.ringChar_ne_zero_of_finite K
  have hp : Nat.Prime p := (CharP.char_is_prime_or_zero K p).resolve_right hp_ne0
  haveI : Fact p.Prime := ⟨hp⟩
  -- Frobenius map x ↦ x^p is an injective ring endomorphism of the finite field K, hence bijective!
  let frobHom : K →+* K := frobenius K p
  have hfrob_inj : Function.Injective frobHom := frobHom.injective
  have hfrob_bij : Function.Bijective frobHom :=
    ⟨hfrob_inj, Finite.injective_iff_surjective.mp hfrob_inj⟩
  let σ : K ≃+* K := RingEquiv.ofBijective frobHom hfrob_bij
  -- If σ x = x for all x : K, then every x ∈ K is a root of X^p - X, forcing |K| ≤ p,
  -- hence |K| = p (since p ∣ |K| via |K| = p^n), contradicting ¬ Nat.Prime |K|!
  refine ⟨σ, ?_⟩
  refine Classical.byContradiction fun hall => ?_
  push_neg at hall
  have hcard_le : Fintype.card K ≤ p := by
    let P : Polynomial K := Polynomial.X ^ p - Polynomial.X
    have hP_ne : P ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun q : Polynomial K => q.coeff p) h0
      have hp1 : p ≠ 1 := hp.ne_one
      simp [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, hp1.symm] at hcoeff
    have hdeg : P.natDegree ≤ p := by
      calc P.natDegree ≤ max (Polynomial.X ^ p : Polynomial K).natDegree (Polynomial.X : Polynomial K).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ ≤ p := by
            rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]
            exact max_le le_rfl (by have := hp.two_le; omega)
    have hsub : (Finset.univ : Finset K) ⊆ P.roots.toFinset := by
      intro x _
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      have hx : x ^ p = x := hall x
      simp [P, hx]
    calc Fintype.card K = (Finset.univ : Finset K).card := rfl
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ p := hdeg
  obtain ⟨n, _, hcard_eq⟩ := FiniteField.card K p
  have hn_pos : 0 < (n : ℕ) := n.pos
  have hle_n : (n : ℕ) ≤ 1 := by
    refine Classical.byContradiction fun hgt => ?_
    have hn2 : 2 ≤ (n : ℕ) := by omega
    have hpow : p ^ 2 ≤ p ^ (n : ℕ) := Nat.pow_le_pow_right hp.pos hn2
    have hlt : p < p ^ 2 := by have := hp.two_le; nlinarith
    rw [← hcard_eq] at hpow
    exact absurd (hpow.trans hcard_le) (not_le_of_gt hlt)
  have hn1 : (n : ℕ) = 1 := by omega
  rw [hn1, pow_one] at hcard_eq
  exact hnp (hcard_eq ▸ hp)

/-- **Phase 5.3 & 5.5 (Necessity — Disconnected Support Graph Over Nonprime `q`, Including `q = 4`)**:
    Whenever `q` is nonprime (`¬ Nat.Prime (Fintype.card K)`, explicitly covering `q = 4`),
    `r = d`, and `supportGraph` has at least two distinct connected components `c₁ ≠ c₂`,
    mixing a nontrivial field automorphism `σ` on `c₁` with `id` on all other components yields
    a non-semilinear unflipped `BlockIso`. -/
theorem nonrigid_of_disconnected_nonprime (hAdm : Admissible K V)
    (hnp : ¬ Nat.Prime (Fintype.card K))
    {dirs : Finset (Direction K V)} (hne : dirs.Nonempty) {r : ℕ}
    {B : Fin r → Direction K V} {hB : ∀ i, B i ∈ dirs}
    {hli : LinearIndependent K (fun i => (B i).rep)}
    {hspan : Submodule.span K (Set.range (fun i => (B i).rep)) = spanDirs dirs}
    (S : AdaptedSystem B hB hli hspan)
    (hr_full : r = Module.finrank K V)
    (i₁ i₂ : Fin r)
    (hdisc : (supportGraph B hli hspan).connectedComponentMk i₁ ≠
      (supportGraph B hli hspan).connectedComponentMk i₂) :
    ∃ (A B' : Presentation K V) (Φ : BlockIso A B'),
      A.dirs = dirs ∧ Φ.IsUnflippedIso ∧
      ¬ ∃ L : SemilinearAuto K V, IsSemilinearMap Φ L := by
  let G := supportGraph B hli hspan
  let c₁ := G.connectedComponentMk i₁
  obtain ⟨σ, a₀, ha₀⟩ := exists_nontrivial_aut_of_not_prime (K := K) hnp
  let σComp : G.ConnectedComponent → (K ≃+* K) := fun c => if c = c₁ then σ else RingEquiv.refl K
  have hR0 : radical dirs = ⊥ := by
    have hadd := Submodule.finrank_quotient_add_finrank (radical dirs)
    have hq_dim : Module.finrank K (V ⧸ radical dirs) = Module.finrank K V := by
      rw [S.quotEquiv.finrank_eq, Module.finrank_fin_fun, hr_full]
    have h0 : Module.finrank K (radical dirs) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp h0
  let αV : V ≃ₗ[K] (Fin r → K) := (Submodule.quotEquivOfEqBot (radical dirs) hR0).symm.trans S.quotEquiv
  let Ψ : Equiv.Perm V :=
    (αV.toEquiv.trans (Equiv.piCongrRight fun i => (σComp (G.connectedComponentMk i)).toEquiv)).trans
      αV.toEquiv.symm
  have hΨ0 : Ψ 0 = 0 := by
    have h1 : (Equiv.piCongrRight fun i => (σComp (G.connectedComponentMk i)).toEquiv) (αV 0) = 0 := by
      ext i; simp [map_zero]
    change αV.symm ((Equiv.piCongrRight fun i => (σComp (G.connectedComponentMk i)).toEquiv) (αV 0)) = 0
    rw [h1, map_zero]
  -- Define target direction map ρ sending d (supported in component c) to ∑ i, σComp c (S.coord d hd i) • (αV_i)
  let mkTargetFunc : (d : Direction K V) → (hd : d ∈ dirs) → Module.Dual K V := fun d hd =>
    let j₀ := Classical.choose (support_nonempty_and_connected B hli hspan d hd).1
    let c := G.connectedComponentMk j₀
    { toFun := fun y => ∑ i : Fin r, σComp c (S.coord d hd i) * (αV y) i
      map_add' := fun y₁ y₂ => by
        simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun t y => by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_; ring }
  have htarget_eval : ∀ (d : Direction K V) (hd : d ∈ dirs) (x : V),
      let j₀ := Classical.choose (support_nonempty_and_connected B hli hspan d hd).1
      let c := G.connectedComponentMk j₀
      mkTargetFunc d hd (Ψ x) = σComp c (d.rep x) := by
    intro d hd x
    set j₀ := Classical.choose (support_nonempty_and_connected B hli hspan d hd).1
    have hj₀ : retainedCoord B hli hspan d hd j₀ ≠ 0 :=
      Classical.choose_spec (support_nonempty_and_connected B hli hspan d hd).1
    set c := G.connectedComponentMk j₀
    change ∑ i : Fin r, σComp c (S.coord d hd i) * (αV (Ψ x)) i = σComp c (d.rep x)
    rw [S.rep_eq_sum d hd x, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    by_cases hai : S.coord d hd i = 0
    · simp [hai]
    · have hic : G.connectedComponentMk i = c :=
        SimpleGraph.ConnectedComponent.sound
          ((support_nonempty_and_connected B hli hspan d hd).2 i j₀
            (fun h0 => hai (by simp [AdaptedSystem.coord, h0])) hj₀)
      have hαΨ : (αV (Ψ x)) i = σComp c ((αV x) i) := by
        simp [Ψ, hic]
      rw [hαΨ]
      rfl
  have htarget_ne0 : ∀ (d : Direction K V) (hd : d ∈ dirs), mkTargetFunc d hd ≠ 0 := by
    intro d hd h0
    obtain ⟨t, ht⟩ := exists_admissible_refill d
    have h1 := htarget_eval d hd t.val
    rw [h0, LinearMap.zero_apply] at h1
    exact ht ((σComp _).injective (h1.symm.trans (map_zero _).symm))
  let ρ : Direction K V → Direction K V := fun d =>
    if hd : d ∈ dirs then Projectivization.mk K (mkTargetFunc d hd) (htarget_ne0 d hd) else d
  let dirs' : Finset (Direction K V) := dirs.image ρ
  -- Prove ρ is injective on dirs (from htarget_eval + Ψ bijective!)
  have hρ_inj : Set.InjOn ρ (dirs : Set (Direction K V)) := by
    intro d₁ hd₁ d₂ hd₂ heq
    have hd₁' : d₁ ∈ dirs := hd₁
    have hd₂' : d₂ ∈ dirs := hd₂
    simp only [ρ, dif_pos hd₁', dif_pos hd₂', Projectivization.mk_eq_mk_iff] at heq
    rcases heq with ⟨u, hu⟩
    -- Compare kernels via Ψ!
    have hker_eq : ∀ x : V, d₁.rep x = 0 ↔ d₂.rep x = 0 := by
      intro x
      have h1 := htarget_eval d₁ hd₁' x
      have h2 := htarget_eval d₂ hd₂' x
      have h3 := congrFun (congrArg DFunLike.coe hu) (Ψ x)
      simp only [Units.smul_def, LinearMap.smul_apply, smul_eq_mul] at h3
      constructor
      · intro hx1
        have : mkTargetFunc d₁ hd₁' (Ψ x) = 0 := by rw [h1, hx1, map_zero]
        rw [← h3] at this
        have h20 : mkTargetFunc d₂ hd₂' (Ψ x) = 0 := (mul_eq_zero.mp this).resolve_left (Units.ne_zero u)
        rw [h2] at h20
        exact (σComp _).injective (h20.trans (map_zero _).symm)
      · intro hx2
        have : mkTargetFunc d₂ hd₂' (Ψ x) = 0 := by rw [h2, hx2, map_zero]
        have h10 : mkTargetFunc d₁ hd₁' (Ψ x) = 0 := by rw [← h3, this, mul_zero]
        rw [h1] at h10
        exact (σComp _).injective (h10.trans (map_zero _).symm)
    -- Two nonzero functionals with identical kernels are proportional, so d₁ = d₂!
    by_contra hne_d
    obtain ⟨x, hx⟩ : ∃ x : V, d₁.rep x ≠ 0 ∧ d₂.rep x = 0 := by
      have hsurj := pairEval_surjective hne_d
      obtain ⟨x, hx⟩ := hsurj (1, 0)
      exact ⟨x, by have h := congrArg Prod.fst hx; dsimp at h; rw [h]; exact one_ne_zero,
        by simpa using congrArg Prod.snd hx⟩
    exact hx.1 ((hker_eq x).mpr hx.2)
  have hpres : PreservesHyperplanePartitions Ψ dirs dirs' ρ := by
    refine ⟨hΨ0, ⟨fun d hd => Finset.mem_image_of_mem ρ hd, hρ_inj, fun d' hd' => ?_⟩, fun d hd => ?_⟩
    · rcases Finset.mem_image.mp hd' with ⟨d, hd, rfl⟩
      exact ⟨d, hd, rfl⟩
    · have hmk : Projectivization.mk K (mkTargetFunc d hd) (htarget_ne0 d hd) = ρ d := by
        simp [ρ, dif_pos hd]
      obtain ⟨c, hc⟩ := Direction.exists_unit_smul_rep (htarget_ne0 d hd) hmk
      set j₀ := Classical.choose (support_nonempty_and_connected B hli hspan d hd).1
      let u : Equiv.Perm K :=
        (σComp (G.connectedComponentMk j₀)).toEquiv.trans (Equiv.mulLeft₀ (c : K)⁻¹ (inv_ne_zero (Units.ne_zero c)))
      refine ⟨u, by simp [u, map_zero], fun x => ?_⟩
      have h1 := htarget_eval d hd x
      have hrep : (ρ d).rep (Ψ x) = (c : K)⁻¹ * mkTargetFunc d hd (Ψ x) := by
        have := congrFun (congrArg DFunLike.coe hc) (Ψ x)
        simp only [Units.smul_def, LinearMap.smul_apply, smul_eq_mul] at this
        rw [← this, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero c), one_mul]
      rw [hrep, h1]
      rfl
  -- Ψ is NOT semilinear: on coordinate i₁ it scales by σ(a₀), on coordinate i₂ by a₀ ≠ σ(a₀)!
  have hnot_semi : ¬ ∃ L : SemilinearAuto K V, ∀ x : V, Ψ x = L.toEquiv x := by
    rintro ⟨L, hL⟩
    let v₁ : V := αV.symm (Pi.single i₁ (1 : K) : Fin r → K)
    let v₂ : V := αV.symm (Pi.single i₂ (1 : K) : Fin r → K)
    have hΨv₁ : Ψ v₁ = v₁ := by
      apply αV.injective; ext i
      simp only [Ψ, v₁, Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.piCongrRight_apply,
        LinearEquiv.apply_symm_apply]
      by_cases hi : i = i₁
      · subst hi; simp [map_one]
      · simp [Pi.single_eq_of_ne hi, map_zero]
    have hΨv₂ : Ψ v₂ = v₂ := by
      apply αV.injective; ext i
      simp only [Ψ, v₂, Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.piCongrRight_apply,
        LinearEquiv.apply_symm_apply]
      by_cases hi : i = i₂
      · subst hi; simp [map_one]
      · simp [Pi.single_eq_of_ne hi, map_zero]
    -- Compare L.aut a₀ on v₁ (gives σ a₀) and on v₂ (gives a₀)!
    have h1 : L.aut a₀ = σ a₀ := by
      have heq := congrArg (fun z => (αV z) i₁) ((hL (a₀ • v₁)).trans (L.map_smul' a₀ v₁))
      dsimp only at heq
      rw [← hL v₁, hΨv₁, αV.map_smul, Pi.smul_apply, smul_eq_mul] at heq
      have hLHS : (αV (Ψ (a₀ • v₁))) i₁ = σ a₀ := by
        simp [Ψ, v₁, σComp, c₁, SimpleGraph.Reachable.refl]
      have hRHS : (αV v₁) i₁ = 1 := by simp [v₁]
      rw [hLHS, hRHS, mul_one] at heq
      exact heq.symm
    have h2 : L.aut a₀ = a₀ := by
      have heq := congrArg (fun z => (αV z) i₂) ((hL (a₀ • v₂)).trans (L.map_smul' a₀ v₂))
      dsimp only at heq
      rw [← hL v₂, hΨv₂, αV.map_smul, Pi.smul_apply, smul_eq_mul] at heq
      have hLHS : (αV (Ψ (a₀ • v₂))) i₂ = a₀ := by
        have hne_c : G.connectedComponentMk i₂ ≠ c₁ := hdisc.symm
        simp [Ψ, v₂, σComp, hne_c]
      have hRHS : (αV v₂) i₂ = 1 := by simp [v₂]
      rw [hLHS, hRHS, mul_one] at heq
      exact heq.symm
    exact ha₀ (h1.symm.trans h2)
  obtain ⟨A, B', Φ, hA, _, hunf, hagree⟩ := transportPresentationByPartition hAdm hne hpres
  exact ⟨A, B', Φ, hA, hunf, not_isSemilinearMap_of_not_semilinear hΨ0 hagree hnot_semi⟩

/-- Helper: for any proper subfield `E < ⊤` of a finite field `K` with `¬ (|K| = 4 ∧ |E| = 2)`,
    there exists an `E`-linear automorphism `g : K ≃ₗ[E] K` fixing `1` that is NOT multiplicative
    (`¬ ∀ x y, g (x * y) = g x * g y`). -/
theorem exists_nonmult_linearEquiv_of_proper_subfield
    (E : Subfield K) [Fintype E]
    (hproper : E < ⊤)
    (hne42 : ¬ (Fintype.card K = 4 ∧ Fintype.card E = 2)) :
    ∃ g : K ≃ₗ[E] K, g 1 = 1 ∧ ¬ ∀ x y : K, g (x * y) = g x * g y := by
  haveI : FiniteDimensional E K := FiniteDimensional.of_fintype_basis (Basis.ofVectorSpace E K)
  let s := Fintype.card E
  let m := Module.finrank E K
  have hcardK : Fintype.card K = s ^ m := Module.card_eq_pow_finrank (K := E) (V := K)
  have hs : 2 ≤ s := Fintype.one_lt_card
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m ≤ 1 := by omega
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have : m = 0 := by omega
      rw [this, pow_zero] at hcardK
      have := Fintype.one_lt_card (α := K); omega
    have hmeq1 : m = 1 := by omega
    rw [hmeq1, pow_one] at hcardK
    apply ne_of_lt hproper
    ext x; simp only [Subfield.mem_top, iff_true]
    have huniv : Finset.univ.filter (fun y : K => y ∈ E) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [← Fintype.card_subtype]
      exact hcardK.symm
    have hx : x ∈ Finset.univ.filter (fun y : K => y ∈ E) := by rw [huniv]; exact Finset.mem_univ x
    exact (Finset.mem_filter.mp hx).2
  -- Step 1: Arithmetic bound m < s^m - s (true whenever s ≥ 2, m ≥ 2, (s, m) ≠ (2, 2))
  have hm_lt : m < s ^ m - s := by
    by_cases hs2 : s = 2
    · have hm3 : 3 ≤ m := by
        refine Classical.byContradiction fun hlt => ?_
        have hm2' : m = 2 := by omega
        rw [hs2, hm2'] at hcardK
        exact hne42 ⟨by norm_num at hcardK; exact hcardK, hs2⟩
      have hind : ∀ n : ℕ, 3 ≤ n → n + 2 < 2 ^ n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ k hk ih => rw [pow_succ']; omega
      rw [hs2]; have := hind m hm3; omega
    · have hs3 : 3 ≤ s := by omega
      have hind : ∀ n : ℕ, 2 ≤ n → n + s < s ^ n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => nlinarith
        | succ k hk ih =>
          rw [pow_succ']
          have h1 : 3 * (k + s) < s * s ^ k := by
            calc 3 * (k + s) ≤ s * (k + s) := Nat.mul_le_mul_right _ hs3
              _ < s * s ^ k := Nat.mul_lt_mul_of_pos_left ih (by omega)
          omega
      have := hind m hm2
      omega
  -- Step 2: Pick an E-basis of K with b₀ = 1 and some b₁ ∉ E (extending {1} to a basis of K)
  have hli1 : LinearIndepOn E id ({(1 : K)} : Set K) :=
    linearIndependent_unique (fun x : ({(1 : K)} : Set K) => (x : K)) (by simp)
  obtain ⟨S_set, _, h1_sub, hS_span, hS_li⟩ :=
    exists_linearIndepOn_id_extension hli1 (Set.subset_univ ({(1 : K)} : Set K))
  let bS : Basis S_set E K := Basis.mk hS_li (by
    intro x _
    have hx : x ∈ Submodule.span E S_set := hS_span (Set.mem_univ x)
    simpa [Set.range_eq_iff, Subtype.range_coe] using hx)
  haveI : Fintype S_set := Fintype.ofFinite _
  have hcardS : Fintype.card S_set = m := (Module.finrank_eq_card_basis bS).symm
  let s₀ : S_set := ⟨1, h1_sub (Set.mem_singleton 1)⟩
  have hb0 : bS s₀ = 1 := by simp [bS, Basis.mk_apply, s₀]
  obtain ⟨s₁, hs₁_ne⟩ : ∃ s₁ : S_set, s₁ ≠ s₀ := by
    have hgt1 : 1 < Fintype.card S_set := by omega
    exact Fintype.exists_ne_of_one_lt_card hgt1 s₀
  -- Step 3: For every w ∈ K \ E, construct an E-linear equiv g_w : K ≃ₗ[E] K with g_w 1 = 1 and g_w (bS s₁) = w!
  have hex_gw : ∀ w : K, w ∉ E → ∃ g : K ≃ₗ[E] K, g 1 = 1 ∧ g (bS s₁) = w := by
    intro w hwE
    -- Express w in basis bS; some coordinate j₀ ≠ s₀ must be nonzero (else w ∈ E)!
    obtain ⟨j₀, hj₀_ne, hj₀_coord⟩ : ∃ j₀ : S_set, j₀ ≠ s₀ ∧ bS.repr w j₀ ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hwE
      have hw_eq : w = (bS.repr w s₀ : K) := by
        have hsum := (bS.sum_repr w).symm
        rw [Finset.sum_eq_single s₀] at hsum
        · simpa [hb0, Algebra.smul_def] using hsum
        · intro j _ hj; rw [hall j hj, zero_smul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hw_eq]
      exact (bS.repr w s₀).property
    -- Define E-linear map T sending bS s₁ ↦ w, bS j₀ ↦ bS s₁ (if j₀ ≠ s₁), and fixing all other bS j!
    let img : S_set → K := fun j =>
      if j = s₁ then w
      else if j = j₀ then bS s₁
      else bS j
    let T : K →ₗ[E] K := bS.constr E img
    have hT_inj : Function.Injective T := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      -- Express x = ∑ j, c j • bS j; then T x = c s₁ • w + ∑_{j ≠ s₁} c j • img j = 0
      -- Taking bS.repr _ j₀ gives c s₁ * (bS.repr w j₀) = 0 (since j₀ ≠ s₁ case puts bS s₁ at j₀,
      -- wait: use the permutation swap s₁ j₀ FIRST, then replace s₁ with w!)
      -- Actually let's check both j₀ = s₁ and j₀ ≠ s₁ cleanly:
      have hT_x : T x = ∑ j : S_set, bS.repr x j • img j := by
        conv_lhs => rw [← bS.sum_repr x]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, Basis.constr_basis]
      rw [hT_x] at hx
      -- First prove bS.repr x s₁ = 0 by applying bS.repr _ j₀!
      have hcs1 : bS.repr x s₁ = 0 := by
        have hrepr := congrArg (fun z => bS.repr z j₀) hx
        dsimp only at hrepr
        rw [map_zero, map_sum] at hrepr
        simp only [map_smul, Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul] at hrepr
        have hterm : ∀ j : S_set, j ≠ s₁ → bS.repr x j * bS.repr (img j) j₀ = 0 := by
          intro j hj
          by_cases hjj0 : j = j₀
          · subst hjj0
            have himg : img j = bS s₁ := by simp [img, hj]
            rw [himg, bS.repr_self, Finsupp.single_eq_of_ne (Ne.symm hj), mul_zero]
          · have himg : img j = bS j := by simp [img, hj, hjj0]
            rw [himg, bS.repr_self, Finsupp.single_eq_of_ne hjj0, mul_zero]
        rw [Finset.sum_eq_single s₁ (fun j _ hj => hterm j hj) (fun h => absurd (Finset.mem_univ _) h)] at hrepr
        simp only [img, ↓reduceIte] at hrepr
        exact (mul_eq_zero.mp hrepr).resolve_right hj₀_coord
      -- Now all remaining terms are basis vectors {bS s₁ (at j₀) and bS j (at j ∉ {s₁, j₀})}!
      rw [← bS.sum_repr x]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hcj : bS.repr x j = 0 := by
        by_cases hjs1 : j = s₁
        · rw [hjs1, hcs1]
        · by_cases hjj0 : j = j₀
          · subst hjj0
            have hrepr := congrArg (fun z => bS.repr z s₁) hx
            dsimp only at hrepr
            rw [map_zero, map_sum] at hrepr
            simp only [map_smul, Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul] at hrepr
            have hterm : ∀ k : S_set, k ≠ j → bS.repr x k * bS.repr (img k) s₁ = 0 := by
              intro k hk
              by_cases hks1 : k = s₁
              · rw [hks1, hcs1, zero_mul]
              · have himg : img k = bS k := by simp [img, hks1, hk]
                rw [himg, bS.repr_self, Finsupp.single_eq_of_ne hks1, mul_zero]
            rw [Finset.sum_eq_single j (fun k _ hk => hterm k hk) (fun h => absurd (Finset.mem_univ _) h)] at hrepr
            have himg : img j = bS s₁ := by simp [img, hjs1]
            rw [himg, bS.repr_self, Finsupp.single_eq_same, mul_one] at hrepr
            exact hrepr
          · have hrepr := congrArg (fun z => bS.repr z j) hx
            dsimp only at hrepr
            rw [map_zero, map_sum] at hrepr
            simp only [map_smul, Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul] at hrepr
            have hterm : ∀ k : S_set, k ≠ j → bS.repr x k * bS.repr (img k) j = 0 := by
              intro k hk
              by_cases hks1 : k = s₁
              · rw [hks1, hcs1, zero_mul]
              · by_cases hkj0 : k = j₀
                · subst hkj0
                  have himg : img k = bS s₁ := by simp [img, hks1]
                  rw [himg, bS.repr_self, Finsupp.single_eq_of_ne (Ne.symm hjs1), mul_zero]
                · have himg : img k = bS k := by simp [img, hks1, hkj0]
                  rw [himg, bS.repr_self, Finsupp.single_eq_of_ne hk, mul_zero]
            rw [Finset.sum_eq_single j (fun k _ hk => hterm k hk) (fun h => absurd (Finset.mem_univ _) h)] at hrepr
            have himg : img j = bS j := by simp [img, hjs1, hjj0]
            rw [himg, bS.repr_self, Finsupp.single_eq_same, mul_one] at hrepr
            exact hrepr
      rw [hcj, zero_smul]
    let g : K ≃ₗ[E] K := LinearEquiv.ofBijective T ⟨hT_inj, LinearMap.injective_iff_surjective.mp hT_inj⟩
    refine ⟨g, ?_, ?_⟩
    · change T 1 = 1
      rw [← hb0, Basis.constr_basis]
      simp [img, hs₁_ne.symm, hj₀_ne.symm, hb0]
    · change T (bS s₁) = w
      rw [Basis.constr_basis]
      simp [img]
  -- Step 4: Any ring automorphism of K fixing E must send bS s₁ to a root of a nonzero
  -- E-polynomial P of degree ≤ m; hence at most m values in K \ E can be attained by ring automorphisms!
  -- Construct nonzero E-polynomial P of degree ≤ m with P.eval (bS s₁) = 0
  have hdep : ¬ LinearIndependent E (fun i : Fin (m + 1) => (bS s₁) ^ (i : ℕ)) := by
    intro hli_pow
    have hle := hli_pow.fintype_card_le_finrank
    simp [m] at hle
  rw [Fintype.linearIndependent_iff] at hdep
  push_neg at hdep
  obtain ⟨c, hc_sum, i_nz, hi_nz⟩ := hdep
  let P : Polynomial K := ∑ i : Fin (m + 1), Polynomial.C (c i : K) * Polynomial.X ^ (i : ℕ)
  have hP_ne0 : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun q : Polynomial K => q.coeff (i_nz : ℕ)) h0
    simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single i_nz] at hcoeff
    · simp only [↓reduceIte] at hcoeff
      exact hi_nz (Subtype.ext hcoeff)
    · intro j _ hji
      rw [if_neg (fun h => hji (Fin.ext h.symm))]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP_deg : P.natDegree ≤ m := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le m, fun i _ => ?_⟩
    calc (Polynomial.C (c i : K) * Polynomial.X ^ (i : ℕ)).natDegree
        ≤ (Polynomial.C (c i : K)).natDegree + (Polynomial.X ^ (i : ℕ)).natDegree :=
          Polynomial.natDegree_mul_le
      _ = (i : ℕ) := by simp
      _ ≤ m := by omega
  have hP_root : P.eval (bS s₁) = 0 := by
    simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    simpa [Algebra.smul_def] using hc_sum
  -- Compare cardinalities: |K \ E| = s^m - s > m ≥ |P.roots.toFinset|!
  let outsideE : Finset K := Finset.univ.filter (fun w : K => w ∉ E)
  have hcard_out : outsideE.card = s ^ m - s := by
    have hcomp : outsideE.card + (Finset.univ.filter (fun w : K => w ∈ E)).card = Fintype.card K := by
      rw [add_comm]
      simpa [outsideE, Finset.card_univ] using
        Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset K)) (p := fun w => w ∈ E)
    have hE_card : (Finset.univ.filter (fun w : K => w ∈ E)).card = s := by
      simp [s, Fintype.card_subtype]
    omega
  have hroots_le : P.roots.toFinset.card ≤ m :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP_deg)
  obtain ⟨w, hw_out, hw_not_root⟩ : ∃ w ∈ outsideE, w ∉ P.roots.toFinset := by
    refine Classical.byContradiction fun hall => ?_
    push_neg at hall
    have hle := Finset.card_le_card (show outsideE ⊆ P.roots.toFinset from fun x hx => hall x hx)
    omega
  have hwE : w ∉ E := (Finset.mem_filter.mp hw_out).2
  obtain ⟨g, hg1, hgw⟩ := hex_gw w hwE
  refine ⟨g, hg1, ?_⟩
  intro hmul
  -- If g were multiplicative, then g fixes E (g e = g (e • 1) = e • g 1 = e) and preserves powers,
  -- so P.eval (g (bS s₁)) = g (P.eval (bS s₁)) = 0, contradicting w = g (bS s₁) ∉ P.roots!
  have hg_pow : ∀ (x : K) (n : ℕ), g (x ^ n) = (g x) ^ n := by
    intro x n
    induction n with
    | zero => simpa using hg1
    | succ k ih => rw [pow_succ, pow_succ, hmul, ih]
  have hPw : P.eval w = 0 := by
    rw [← hgw]
    simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have h1 : ∑ i : Fin (m + 1), (c i : K) * g (bS s₁) ^ (i : ℕ) =
        g (∑ i : Fin (m + 1), (c i : K) * (bS s₁) ^ (i : ℕ)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hg_pow (bS s₁) (i : ℕ)]
      have hsm : g (c i • (bS s₁) ^ (i : ℕ)) = c i • g ((bS s₁) ^ (i : ℕ)) :=
        g.map_smul (c i) _
      simpa [Algebra.smul_def] using hsm.symm
    rw [h1]
    have hzero : ∑ i : Fin (m + 1), (c i : K) * (bS s₁) ^ (i : ℕ) = 0 := by
      simpa [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] using hP_root
    rw [hzero, map_zero]
  apply hw_not_root
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, Polynomial.IsRoot.def]
  exact hPw

/-- **Phase 5.4 (Necessity — Proper Component Subfield `E < ⊤` with `(q, |E|) ≠ (4, 2)`)**:
    Whenever `r = d ≥ 2`, `supportGraph` is connected, and the minimal field `E = S.compField c`
    is a proper subfield of `K` with `¬ (|K| = 4 ∧ |E| = 2)`, applying a non-multiplicative
    `E`-linear automorphism `g : K ≃ₗ[E] K` (`g 1 = 1`) coordinatewise yields a non-semilinear
    unflipped `BlockIso`. -/
theorem nonrigid_of_proper_compField (hAdm : Admissible K V)
    {dirs : Finset (Direction K V)} (hne : dirs.Nonempty) {r : ℕ}
    {B : Fin r → Direction K V} {hB : ∀ i, B i ∈ dirs}
    {hli : LinearIndependent K (fun i => (B i).rep)}
    {hspan : Submodule.span K (Set.range (fun i => (B i).rep)) = spanDirs dirs}
    (S : AdaptedSystem B hB hli hspan)
    (hr_full : r = Module.finrank K V)
    (hconn : (supportGraph B hli hspan).Connected)
    (c₀ : (supportGraph B hli hspan).ConnectedComponent)
    (hproper : S.compField c₀ < ⊤)
    (hne42 : letI : Fintype (S.compField c₀) := Fintype.ofFinite _
             ¬ (Fintype.card K = 4 ∧ Fintype.card (S.compField c₀) = 2)) :
    ∃ (A B' : Presentation K V) (Φ : BlockIso A B'),
      A.dirs = dirs ∧ B'.dirs = dirs ∧ Φ.IsUnflippedIso ∧
      ¬ ∃ L : SemilinearAuto K V, IsSemilinearMap Φ L := by
  let E := S.compField c₀
  letI : Fintype E := Fintype.ofFinite _
  let G := supportGraph B hli hspan
  have hd3 : 3 ≤ Module.finrank K V := by rcases hAdm with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  obtain ⟨g, hg1, hg_notmul⟩ := exists_nonmult_linearEquiv_of_proper_subfield E hproper hne42
  have hcomp_all : ∀ i : Fin r, G.connectedComponentMk i = c₀ := by
    obtain ⟨j₀, hj₀⟩ := c₀.exists_rep
    intro i
    exact (SimpleGraph.ConnectedComponent.sound (hconn i j₀)).trans hj₀
  have hR0 : radical dirs = ⊥ := by
    have hadd := Submodule.finrank_quotient_add_finrank (radical dirs)
    have hq_dim : Module.finrank K (V ⧸ radical dirs) = Module.finrank K V := by
      rw [S.quotEquiv.finrank_eq, Module.finrank_fin_fun, hr_full]
    have h0 : Module.finrank K (radical dirs) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp h0
  let αV : V ≃ₗ[K] (Fin r → K) := (Submodule.quotEquivOfEqBot (radical dirs) hR0).symm.trans S.quotEquiv
  let Ψ : Equiv.Perm V :=
    (αV.toEquiv.trans (Equiv.piCongrRight fun _ => g.toEquiv)).trans αV.toEquiv.symm
  have hΨ0 : Ψ 0 = 0 := by
    have h1 : (Equiv.piCongrRight fun _ : Fin r => g.toEquiv) (αV 0) = 0 := by
      ext i; simp [map_zero]
    change αV.symm ((Equiv.piCongrRight fun _ : Fin r => g.toEquiv) (αV 0)) = 0
    rw [h1, map_zero]
  -- Since g is E-linear (with σ = id on E!), Ψ maps every d ∈ dirs onto ITSELF (`ρ = id`)!
  have hpres : PreservesHyperplanePartitions Ψ dirs dirs id := by
    refine ⟨hΨ0, Set.bijOn_id _, fun d hd => ?_⟩
    obtain ⟨i₀, hi₀⟩ := (support_nonempty_and_connected B hli hspan d hd).1
    have ha₀ : S.coord d hd i₀ ≠ 0 := mul_ne_zero (inv_ne_zero (Units.ne_zero _)) hi₀
    have hmem : ∀ i : Fin r, (S.coord d hd i₀)⁻¹ * S.coord d hd i ∈ E := by
      intro i
      by_cases hi : S.coord d hd i = 0
      · rw [hi, mul_zero]; exact E.zero_mem
      · rw [show (S.coord d hd i₀)⁻¹ * S.coord d hd i = S.coord d hd i / S.coord d hd i₀ by
          rw [div_eq_inv_mul]]
        apply Subfield.subset_closure
        exact ⟨d, hd, i₀, i, hcomp_all i₀, hcomp_all i, ha₀, hi, rfl⟩
    let u : Equiv.Perm K :=
      ((Equiv.mulLeft₀ (S.coord d hd i₀)⁻¹ (inv_ne_zero ha₀)).trans g.toEquiv).trans
        (Equiv.mulLeft₀ (S.coord d hd i₀) ha₀)
    refine ⟨u, by simp [u, map_zero], fun x => ?_⟩
    simp only [id]
    have hsum : d.rep (Ψ x) = S.coord d hd i₀ * g ((S.coord d hd i₀)⁻¹ * d.rep x) := by
      rw [S.rep_eq_sum d hd (Ψ x), S.rep_eq_sum d hd x, Finset.mul_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hαΨ : S.quotEquiv (Submodule.Quotient.mk (Ψ x)) i = g (S.quotEquiv (Submodule.Quotient.mk x) i) := by
        change (αV (Ψ x)) i = g ((αV x) i)
        simp [Ψ]
      rw [hαΨ]
      let e_i : E := ⟨(S.coord d hd i₀)⁻¹ * S.coord d hd i, hmem i⟩
      have hsm : g (e_i • S.quotEquiv (Submodule.Quotient.mk x) i) =
          e_i • g (S.quotEquiv (Submodule.Quotient.mk x) i) := g.map_smul e_i _
      have hsm' : g (((S.coord d hd i₀)⁻¹ * S.coord d hd i) * S.quotEquiv (Submodule.Quotient.mk x) i) =
          ((S.coord d hd i₀)⁻¹ * S.coord d hd i) * g (S.quotEquiv (Submodule.Quotient.mk x) i) := by
        simpa [Algebra.smul_def, e_i] using hsm
      rw [← mul_assoc, hsm', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ ha₀, one_mul]
    rw [hsum]
    rfl
  -- Ψ is NOT semilinear: if Ψ = L, then on coordinate i₀ = 0, g(c * t) = L.aut c * g(t) for all c, t,
  -- plugging t = 1 gives L.aut c = g c, so g(c * t) = g c * g t, contradicting hg_notmul!
  have hnot_semi : ¬ ∃ L : SemilinearAuto K V, ∀ x : V, Ψ x = L.toEquiv x := by
    rintro ⟨L, hL⟩
    apply hg_notmul
    intro c t
    let i0 : Fin r := ⟨0, by omega⟩
    let vt : V := αV.symm (Pi.single i0 t : Fin r → K)
    have h1 := congrArg (fun z => (αV z) i0) ((hL (c • vt)).trans (L.map_smul' c vt))
    dsimp only at h1
    rw [← hL vt, αV.map_smul, Pi.smul_apply, smul_eq_mul] at h1
    have hα_act : ∀ z : V, (αV (Ψ z)) i0 = g ((αV z) i0) := fun z => by simp [Ψ]
    rw [hα_act (c • vt), hα_act vt, αV.map_smul, Pi.smul_apply, smul_eq_mul] at h1
    have hvt : (αV vt) i0 = t := by simp [vt]
    rw [hvt] at h1
    -- Also evaluate at t = 1 to get L.aut c = g c!
    let v1 : V := αV.symm (Pi.single i0 (1 : K) : Fin r → K)
    have h2 := congrArg (fun z => (αV z) i0) ((hL (c • v1)).trans (L.map_smul' c v1))
    dsimp only at h2
    rw [← hL v1, αV.map_smul, Pi.smul_apply, smul_eq_mul] at h2
    rw [hα_act (c • v1), hα_act v1, αV.map_smul, Pi.smul_apply, smul_eq_mul] at h2
    have hv1 : (αV v1) i0 = 1 := by simp [v1]
    rw [hv1, mul_one, hg1, mul_one] at h2
    rw [h1, h2]
  obtain ⟨A, B', Φ, hA, hB', hunf, hagree⟩ := transportPresentationByPartition hAdm hne hpres
  exact ⟨A, B', Φ, hA, hB', hunf, not_isSemilinearMap_of_not_semilinear hΨ0 hagree hnot_semi⟩

end NecessityConstructions

section ThresholdAttainment

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V] [DecidableEq V]

/-- Helper: when a finite field `K` has square cardinality `Fintype.card K = s ^ 2` (`s ≥ 2`),
    it contains a subfield `E : Subfield K` of exact cardinality `s`. -/
lemma exists_subfield_of_sq_card {s : ℕ} (hs : 2 ≤ s) (hsq : Fintype.card K = s ^ 2) :
    ∃ E : Subfield K, letI : Fintype E := Fintype.ofFinite _; Fintype.card E = s := by
  let p := ringChar K
  haveI : CharP K p := ringChar.charP K
  have hp_ne0 : p ≠ 0 := CharP.ringChar_ne_zero_of_finite K
  have hp : Nat.Prime p := (CharP.char_is_prime_or_zero K p).resolve_right hp_ne0
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, _, hcard_eq⟩ := FiniteField.card K p
  have hs_dvd : s ∣ p ^ (n : ℕ) := by
    rw [← hcard_eq, hsq, sq]; exact dvd_mul_right s s
  obtain ⟨k, _, hsk⟩ := (Nat.dvd_prime_pow hp).mp hs_dvd
  -- Frobenius^k is a ring endomorphism x ↦ x^(p^k) = x^s, so its fixed set {x | x^s = x} is a Subfield K!
  let φ : K →+* K := (frobenius K p) ^ k
  have hpow_frob : ∀ (m : ℕ) (x : K), ((frobenius K p) ^ m) x = x ^ (p ^ m) := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ j ih =>
      intro x
      rw [pow_succ]
      change ((frobenius K p) ^ j) (frobenius K p x) = x ^ (p ^ (j + 1))
      rw [ih, frobenius_def, ← pow_mul, ← pow_succ']
  have hφ_apply : ∀ x : K, φ x = x ^ s := fun x => by
    rw [hsk]; exact hpow_frob k x
  let E : Subfield K :=
    { carrier := { x : K | φ x = x }
      zero_mem' := map_zero φ
      one_mem' := map_one φ
      add_mem' := fun {x y} hx hy => by show φ (x + y) = x + y; rw [map_add, hx, hy]
      neg_mem' := fun {x} hx => by show φ (-x) = -x; rw [map_neg, hx]
      mul_mem' := fun {x y} hx hy => by show φ (x * y) = x * y; rw [map_mul, hx, hy]
      inv_mem' := fun {x} hx => by show φ x⁻¹ = x⁻¹; rw [map_inv₀, hx] }
  letI : Fintype E := Fintype.ofFinite _
  refine ⟨E, ?_⟩
  -- Upper bound |E| ≤ s: every x ∈ E is a root of X^s - X of degree s
  have hle : Fintype.card E ≤ s := by
    let P : Polynomial K := Polynomial.X ^ s - Polynomial.X
    have hP_ne : P ≠ 0 := by
      intro h0
      have hc := congrArg (fun q : Polynomial K => q.coeff s) h0
      have hs1 : s ≠ 1 := by omega
      simp [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, hs1.symm] at hc
    have hdeg : P.natDegree ≤ s := by
      calc P.natDegree ≤ max (Polynomial.X ^ s : Polynomial K).natDegree (Polynomial.X : Polynomial K).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ ≤ s := by rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]; exact max_le le_rfl (by omega)
    have hsub : Finset.univ.filter (fun x : K => x ∈ E) ⊆ P.roots.toFinset := by
      intro x hx
      have hxE : x ^ s = x := by rw [← hφ_apply]; exact (Finset.mem_filter.mp hx).2
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp [P, hxE]
    calc Fintype.card E = (Finset.univ.filter (fun x : K => x ∈ E)).card := by simp [Fintype.card_subtype]
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ s := hdeg
  -- Lower bound s ≤ |E|: Kˣ is cyclic of order s^2 - 1 = (s - 1)*(s + 1); powers of u^(s + 1) + {0} give s elements!
  have hge : s ≤ Fintype.card E := by
    obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Kˣ)
    have hord_u : orderOf u = s ^ 2 - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, Fintype.card_units, hsq]
    let v : Kˣ := u ^ (s + 1)
    have hord_v : orderOf v = s - 1 := by
      dsimp only [v]
      rw [orderOf_pow, hord_u]
      have hfac : s ^ 2 - 1 = (s - 1) * (s + 1) := by
        zify [show 1 ≤ s by omega, show 1 ≤ s ^ 2 by nlinarith]; ring
      rw [hfac, Nat.gcd_eq_right (dvd_mul_left (s + 1) (s - 1)), Nat.mul_div_cancel _ (by omega)]
    -- Map Fin (s - 1) injectively into E \ {0} via j ↦ (v^j : K)
    have hv_mem : ∀ j : Fin (s - 1), ((v ^ (j : ℕ) : Kˣ) : K) ∈ E := by
      intro j
      show φ ((v ^ (j : ℕ) : Kˣ) : K) = ((v ^ (j : ℕ) : Kˣ) : K)
      rw [hφ_apply]
      let m : ℕ := j
      change ((v ^ m : Kˣ) : K) ^ s = ((v ^ m : Kˣ) : K)
      have hpow1 : (v ^ m) ^ (s - 1) = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, ← hord_v, pow_orderOf_eq_one, one_pow]
      have hval1 : ((v ^ m : Kˣ) : K) ^ (s - 1) = 1 := by
        rw [← Units.val_pow_eq_pow_val, hpow1, Units.val_one]
      rw [show s = (s - 1) + 1 by omega, pow_succ, hval1, one_mul]
    let f : Option (Fin (s - 1)) → E := fun o =>
      match o with
      | none => ⟨0, E.zero_mem⟩
      | some j => ⟨((v ^ (j : ℕ) : Kˣ) : K), hv_mem j⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some j =>
          exfalso
          have := congrArg Subtype.val hab
          exact (v ^ (j : ℕ)).ne_zero this.symm
      | some i =>
        cases b with
        | none =>
          exfalso
          have := congrArg Subtype.val hab
          exact (v ^ (i : ℕ)).ne_zero this
        | some j =>
          congr 1
          have hveq : v ^ (i : ℕ) = v ^ (j : ℕ) := Units.ext (congrArg Subtype.val hab)
          let ai : ℕ := i
          let aj : ℕ := j
          have hmod : ai % (s - 1) = aj % (s - 1) := by
            rw [← hord_v]; exact pow_inj_mod.mp hveq
          rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod
          exact Fin.ext hmod
    have hcard_opt : Fintype.card (Option (Fin (s - 1))) = s := by
      rw [Fintype.card_option, Fintype.card_fin]; omega
    calc s = Fintype.card (Option (Fin (s - 1))) := hcard_opt.symm
      _ ≤ Fintype.card E := Fintype.card_le_of_injective f hf_inj
  exact le_antisymm hle hge

/-- Helper for Case 2 of `unflipped_threshold_attainment`: when `d = 3` and `q = s^2 ≥ 9`,
    `ℙ(E^3)` over the subfield `E ⊆ K` of cardinality `s` attains `n = q + s + 1 = B(3, q)`
    with a non-semilinear unflipped `BlockIso`. -/
private theorem attainment_d3_sq (hAdm : Admissible K V)
    (hd3_eq : Module.finrank K V = 3)
    (hq9 : 9 ≤ Fintype.card K)
    (hsq : (Nat.sqrt (Fintype.card K)) ^ 2 = Fintype.card K) :
    ∃ (A B : Presentation K V) (Φ : BlockIso A B),
      A.dirs.card = Fintype.card K + Nat.sqrt (Fintype.card K) + 1 ∧
      Φ.IsUnflippedIso ∧
      ¬ ∃ L : SemilinearAuto K V, IsSemilinearMap Φ L := by
  letI : Fintype (Direction K V) := fintypeDirection
  let d := Module.finrank K V
  let bV : Basis (Fin d) K V := Module.finBasis K V
  let bD : Basis (Fin d) K (Module.Dual K V) := bV.dualBasis
  let s := Nat.sqrt (Fintype.card K)
  have hs3 : 3 ≤ s := Nat.le_sqrt.mpr (by omega)
  obtain ⟨E, hE_card⟩ := exists_subfield_of_sq_card (K := K) (s := s) (by omega) hsq.symm
  letI : Fintype E := Fintype.ofFinite _
  let dirs_E : Finset (Direction K V) :=
    Finset.univ.filter (fun f : Direction K V =>
      ∃ c : Kˣ, ∀ i : Fin d, (c : K) * bD.repr f.rep i ∈ E)
  -- Helper: scaling relation between a representative and bD.repr
  have hrepr_mk : ∀ {g : Module.Dual K V} (hg : g ≠ 0) (c : Kˣ),
      c • (Projectivization.mk K g hg).rep = g →
      ∀ j : Fin d, (c : K) * bD.repr (Projectivization.mk K g hg).rep j = bD.repr g j := by
    intro g hg c hc j
    have h := congrArg (fun f => bD.repr f j) hc
    simpa [Units.smul_def, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] using h
  -- Basis directions B_dir i = [bD i] ∈ dirs_E
  let B_dir : Fin d → Direction K V := fun i => Projectivization.mk K (bD i) (bD.ne_zero i)
  have hB_mem : ∀ i : Fin d, B_dir i ∈ dirs_E := by
    intro i
    simp only [dirs_E, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨c, hc⟩ := Direction.exists_unit_smul_rep (bD.ne_zero i) (d := B_dir i) rfl
    refine ⟨c, fun j => ?_⟩
    rw [hrepr_mk (bD.ne_zero i) c hc j, bD.repr_self]
    by_cases hij : j = i
    · subst hij; simp [E.one_mem]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hij)]; exact E.zero_mem
  have hex_u : ∀ i : Fin d, ∃ u : Kˣ, u • (B_dir i).rep = bD i :=
    fun i => Direction.exists_unit_smul_rep (bD.ne_zero i) (d := B_dir i) rfl
  let uB : Fin d → Kˣ := fun i => Classical.choose (hex_u i)
  have huB : ∀ i : Fin d, (B_dir i).rep = (uB i : K)⁻¹ • bD i := fun i => by
    have hc := Classical.choose_spec (hex_u i)
    rw [← hc, Units.smul_def, smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul]
  have hB_li : LinearIndependent K (fun i : Fin d => (B_dir i).rep) := by
    have hfun : (fun i : Fin d => (B_dir i).rep) = fun i => (uB i)⁻¹ • bD i := by
      ext i x
      rw [huB i]
      simp [Units.smul_def, Units.val_inv_eq_inv_val]
    rw [hfun]
    exact bD.linearIndependent.units_smul (fun i => (uB i)⁻¹)
  have hB_span : Submodule.span K (Set.range (fun i : Fin d => (B_dir i).rep)) = spanDirs dirs_E := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (hB_mem i)))
    · have htop : Submodule.span K (Set.range (fun i : Fin d => (B_dir i).rep)) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hB_li, Fintype.card_fin, Subspace.dual_finrank_eq])
      rw [htop]; exact le_top
  -- Exact coordinate formula: bD.repr f.rep i = (uB i)⁻¹ * retainedCoord B_dir f i
  have hcoord_eq : ∀ (f : Direction K V) (hf : f ∈ dirs_E) (i : Fin d),
      bD.repr f.rep i = (uB i : K)⁻¹ * retainedCoord B_dir hB_li hB_span f hf i := by
    intro f hf i
    have hrep := rep_eq_sum_retainedCoord B_dir hB_li hB_span f hf
    conv_lhs => rw [hrep]
    rw [map_sum, Finsupp.coe_finset_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · rw [map_smul, huB i, map_smul, bD.repr_self, Finsupp.coe_smul, Finsupp.coe_smul,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Finsupp.single_eq_same, mul_one, mul_comm]
    · intro m _ hmi
      rw [map_smul, huB m, map_smul, bD.repr_self, Finsupp.coe_smul, Finsupp.coe_smul,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Finsupp.single_eq_of_ne hmi, mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hne_E : dirs_E.Nonempty := ⟨B_dir ⟨0, by omega⟩, hB_mem _⟩
  -- Support graph on B_dir is complete (every pair i ≠ j is joined by [bD i + bD j] ∈ dirs_E)!
  have hconn_E : (supportGraph B_dir hB_li hB_span).Connected := by
    haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    refine ⟨fun i j => ?_⟩
    by_cases hij : i = j
    · subst hij; exact SimpleGraph.Reachable.refl _
    · apply SimpleGraph.Adj.reachable
      refine ⟨hij, ?_⟩
      let f_ij : Module.Dual K V := bD i + bD j
      have hf_ne : f_ij ≠ 0 := by
        intro h0
        have h1 := congrArg (fun g => bD.repr g i) h0
        simp [f_ij, bD.repr_self, Finsupp.single_eq_of_ne (Ne.symm hij)] at h1
      let d_ij : Direction K V := Projectivization.mk K f_ij hf_ne
      obtain ⟨c, hc⟩ := Direction.exists_unit_smul_rep hf_ne (d := d_ij) rfl
      have hd_mem : d_ij ∈ dirs_E := by
        simp only [dirs_E, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨c, fun k => ?_⟩
        rw [hrepr_mk hf_ne c hc k]
        simp only [f_ij, map_add, Finsupp.coe_add, Pi.add_apply, bD.repr_self]
        refine E.add_mem ?_ ?_
        · by_cases hki : k = i
          · subst hki; simp [E.one_mem]
          · rw [Finsupp.single_eq_of_ne (Ne.symm hki)]; exact E.zero_mem
        · by_cases hkj : k = j
          · subst hkj; simp [E.one_mem]
          · rw [Finsupp.single_eq_of_ne (Ne.symm hkj)]; exact E.zero_mem
      refine ⟨d_ij, hd_mem, ?_, ?_⟩
      · intro h0
        have h1 := hrepr_mk hf_ne c hc i
        rw [hcoord_eq d_ij hd_mem i, h0, mul_zero, mul_zero] at h1
        simp [f_ij, bD.repr_self, Finsupp.single_eq_of_ne (Ne.symm hij)] at h1
      · intro h0
        have h1 := hrepr_mk hf_ne c hc j
        rw [hcoord_eq d_ij hd_mem j, h0, mul_zero, mul_zero] at h1
        simp [f_ij, bD.repr_self, Finsupp.single_eq_of_ne hij] at h1
  -- AdaptedSystem S has S.compField c₀ ≤ E < ⊤!
  obtain ⟨S⟩ := exists_adaptedSystem B_dir hB_mem hB_li hB_span
  let c₀ := (supportGraph B_dir hB_li hB_span).connectedComponentMk ⟨0, by omega⟩
  have hcomp_le_E : S.compField c₀ ≤ E := by
    obtain ⟨hconn_c, T_c, hfield_c⟩ := adaptedSystem_compField_eq_minimalField S c₀
    rw [hfield_c]
    let μ : {i : Fin d // (supportGraph B_dir hB_li hB_span).connectedComponentMk i = c₀} → Kˣ :=
      fun i => uB i.val
    apply minimalField_le_of_realizable T_c E μ
    intro f
    obtain ⟨c, hc⟩ := (Finset.mem_filter.mp f.property.1).2
    refine ⟨c, fun i => ?_⟩
    change (c : K) * ((uB i.val : K)⁻¹ * retainedCoord B_dir hB_li hB_span f.val f.property.1 i.val) ∈ E
    rw [← hcoord_eq f.val f.property.1 i.val]
    exact hc i.val
  have hproper_c₀ : S.compField c₀ < ⊤ := by
    refine lt_of_le_of_lt hcomp_le_E ?_
    rw [lt_top_iff_ne_top]
    intro htop
    have hcardE_eq : Fintype.card E = Fintype.card K := by
      rw [Fintype.card_subtype]; simp [htop]
    rw [hE_card, ← hsq] at hcardE_eq
    nlinarith
  -- Compute exact cardinality dirs_E.card = Nproj s 3 = q + s + 1 via bijection with Projectivization E (Fin d → E)
  have hcard_dirs_E : dirs_E.card = Fintype.card K + s + 1 := by
    letI : Fintype (Projectivization E (Fin d → E)) := Fintype.ofFinite _
    have hcard_PE : Fintype.card (Projectivization E (Fin d → E)) = Nproj s d := by
      have hs1 : 0 < s - 1 := by omega
      let N : Finset (Fin d → E) := Finset.univ.erase 0
      have hcardN : N.card = s ^ d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, hE_card]
      have hdouble : N.card = (s - 1) * Fintype.card (Projectivization E (Fin d → E)) := by
        have hbij : N.card = ((Finset.univ : Finset (Projectivization E (Fin d → E))) ×ˢ
            (Finset.univ : Finset Eˣ)).card := by
          symm
          refine Finset.card_bij (fun (p : Projectivization E (Fin d → E) × Eˣ) _ => (p.2 : E) • p.1.rep) ?_ ?_ ?_
          · rintro ⟨p, c⟩ _
            exact Finset.mem_erase.mpr ⟨smul_ne_zero c.ne_zero p.rep_nonzero, Finset.mem_univ _⟩
          · rintro ⟨p₁, c₁⟩ _ ⟨p₂, c₂⟩ _ heq
            dsimp only at heq
            have hp : p₁ = p₂ := by
              rw [← Projectivization.mk_rep p₁, ← Projectivization.mk_rep p₂, Projectivization.mk_eq_mk_iff]
              refine ⟨c₁⁻¹ * c₂, ?_⟩
              rw [Units.smul_def, Units.val_mul, Units.val_inv_eq_inv_val, mul_smul]
              change (c₁ : E)⁻¹ • ((c₂ : E) • p₂.rep) = p₁.rep
              rw [← heq, ← mul_smul, inv_mul_cancel₀ c₁.ne_zero, one_smul]
            subst hp
            have hc : (c₁ : E) = (c₂ : E) := by
              have hsub : ((c₁ : E) - (c₂ : E)) • p₁.rep = 0 := by
                rw [sub_smul]; change (c₁ : E) • p₁.rep - (c₂ : E) • p₁.rep = 0; rw [heq, sub_self]
              exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right p₁.rep_nonzero)
            exact Prod.ext rfl (Units.ext hc)
          · intro v hv
            have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
            let p := Projectivization.mk E v hv0
            obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff E p.rep v p.rep_nonzero hv0).mp
              (Projectivization.mk_rep p)
            refine ⟨(p, a⁻¹), Finset.mem_univ _, ?_⟩
            dsimp only; change (a⁻¹ : Eˣ) • p.rep = v; rw [← ha, inv_smul_smul]
        rw [hbij, Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_units,
          hE_card, mul_comm]
      apply Nat.eq_of_mul_eq_mul_left hs1
      rw [Nproj_mul_sub_one, ← hcardN, hdouble]
    have hsum_ne : ∀ p : Projectivization E (Fin d → E), (∑ i : Fin d, (p.rep i : K) • bD i) ≠ 0 := by
      intro p h0
      apply p.rep_nonzero
      ext i
      simpa using Fintype.linearIndependent_iff.mp bD.linearIndependent (fun j => (p.rep j : K)) h0 i
    let emb : Projectivization E (Fin d → E) → Direction K V :=
      fun p => Projectivization.mk K (∑ i : Fin d, (p.rep i : K) • bD i) (hsum_ne p)
    have hbij_E : dirs_E.card = Fintype.card (Projectivization E (Fin d → E)) := by
      rw [← Finset.card_univ]
      symm
      refine Finset.card_bij (fun p _ => emb p) ?_ ?_ ?_
      · intro p _
        simp only [dirs_E, Finset.mem_filter, Finset.mem_univ, true_and]
        obtain ⟨c, hc⟩ := Direction.exists_unit_smul_rep (hsum_ne p) (d := emb p) rfl
        refine ⟨c, fun i => ?_⟩
        rw [hrepr_mk (hsum_ne p) c hc i, map_sum, Finsupp.coe_finset_sum, Finset.sum_apply,
          Finset.sum_eq_single i]
        · rw [map_smul, bD.repr_self]; simp [(p.rep i).property]
        · intro j _ hji; rw [map_smul, bD.repr_self]; simp [Finsupp.single_eq_of_ne hji]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro p₁ _ p₂ _ heq
        dsimp only [emb] at heq
        rw [Projectivization.mk_eq_mk_iff] at heq
        rcases heq with ⟨u, hu⟩
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, p₂.rep i₀ ≠ 0 :=
          Classical.byContradiction fun hall => by push_neg at hall; exact p₂.rep_nonzero (funext hall)
        have hcoord : ∀ i : Fin d, (u : K) * (p₂.rep i : K) = (p₁.rep i : K) := by
          intro i
          have h1 := congrArg (fun g => bD.repr g i) hu
          dsimp only at h1
          rw [Units.smul_def, bD.repr.map_smul, map_sum, map_sum, Finsupp.coe_smul,
            Finsupp.coe_finset_sum, Finsupp.coe_finset_sum, Pi.smul_apply,
            Finset.sum_apply, Finset.sum_apply, smul_eq_mul] at h1
          rw [Finset.sum_eq_single i _ (fun h => absurd (Finset.mem_univ _) h),
            Finset.sum_eq_single i _ (fun h => absurd (Finset.mem_univ _) h)] at h1
          · simpa [map_smul, bD.repr_self] using h1
          · intro j _ hji; simp [map_smul, bD.repr_self, Finsupp.single_eq_of_ne hji]
          · intro j _ hji; simp [map_smul, bD.repr_self, Finsupp.single_eq_of_ne hji]
        have huE : (u : K) ∈ E := by
          have hp20 : (p₂.rep i₀ : K) ≠ 0 := fun h => hi₀ (Subtype.ext h)
          have hu_eq : (u : K) = (p₁.rep i₀ : K) / (p₂.rep i₀ : K) := by
            field_simp [hp20]; exact hcoord i₀
          rw [hu_eq]
          exact E.div_mem (p₁.rep i₀).property (p₂.rep i₀).property
        have huE_ne : (⟨(u : K), huE⟩ : E) ≠ 0 := fun h => Units.ne_zero u (congrArg Subtype.val h)
        rw [← Projectivization.mk_rep p₁, ← Projectivization.mk_rep p₂, Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 ⟨(u : K), huE⟩ huE_ne, ?_⟩
        ext i; exact hcoord i
      · intro f hf
        obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hf).2
        let v : Fin d → E := fun i => ⟨(c : K) * bD.repr f.rep i, hc i⟩
        have hv0 : v ≠ 0 := by
          intro h0
          apply f.rep_nonzero
          rw [← bD.sum_repr f.rep]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hi : (c : K) * bD.repr f.rep i = 0 := congrArg (fun w : Fin d → E => (w i : K)) h0
          rw [(mul_eq_zero.mp hi).resolve_left (Units.ne_zero c), zero_smul]
        let p : Projectivization E (Fin d → E) := Projectivization.mk E v hv0
        refine ⟨p, Finset.mem_univ _, ?_⟩
        dsimp only [emb]
        obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff E p.rep v p.rep_nonzero hv0).mp
          (Projectivization.mk_rep p)
        rw [← Projectivization.mk_rep f, Projectivization.mk_eq_mk_iff]
        have ha_ne : ((a : E) : K) ≠ 0 := fun h => a.ne_zero (Subtype.ext h)
        have hlam_ne : ((a : E) : K) * (c : K) ≠ 0 := mul_ne_zero ha_ne (Units.ne_zero c)
        refine ⟨Units.mk0 _ hlam_ne, ?_⟩
        conv_lhs => rw [← bD.sum_repr f.rep]
        rw [Units.smul_def, Units.val_mk0, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hai := congrArg (fun w : Fin d → E => (w i : K)) ha
        simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Subfield.coe_mul, v] at hai
        rw [smul_smul, mul_assoc, hai]
    rw [hbij_E, hcard_PE]
    dsimp only [d]
    rw [hd3_eq, Nproj_three (by omega), ← hsq]
  obtain ⟨A, B', Φ, hA, _, hunf, hnot⟩ := nonrigid_of_proper_compField hAdm hne_E S rfl hconn_E c₀
    hproper_c₀ (by intro ⟨h4, _⟩; omega)
  exact ⟨A, B', Φ, by rw [hA, hcard_dirs_E], hunf, hnot⟩

/-- **Phase 5.6 (Corollary 4.5(2) — Exact Non-Rigid Attainment at `n = B(d, q)`)**:
    For **every** admissible finite field `K` and finite-dimensional `K`-vector space `V`,
    there exist valid presentations `A, B : Presentation K V` and an unflipped `Φ : BlockIso A B`
    with exact direction count `A.dirs.card = unflippedThreshold (Module.finrank K V) (Fintype.card K)`
    that is NOT represented by any semilinear automorphism `L ∈ ΓL(V)`. -/
theorem unflipped_threshold_attainment (hAdm : Admissible K V) :
    ∃ (A B : Presentation K V) (Φ : BlockIso A B),
      A.dirs.card = unflippedThreshold (Module.finrank K V) (Fintype.card K) ∧
      Φ.IsUnflippedIso ∧
      ¬ ∃ L : SemilinearAuto K V, IsSemilinearMap Φ L := by
  letI : Fintype (Direction K V) := fintypeDirection
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hd3 : 3 ≤ Module.finrank K V := by rcases hAdm with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  let d := Module.finrank K V
  let bV : Basis (Fin d) K V := Module.finBasis K V
  let bD : Basis (Fin d) K (Module.Dual K V) := bV.dualBasis
  let lastIdx : Fin d := ⟨d - 1, by omega⟩
  -- Standard hyperplane W_sub = ker (eval at bV lastIdx) = span {bD i | i ≠ lastIdx} of dim d - 1
  let W_sub : Submodule K (Module.Dual K V) :=
    LinearMap.ker (LinearMap.applyₗ (R := K) (M := V) (M₂ := K) (bV lastIdx))
  have hW_fin : Module.finrank K W_sub = d - 1 := by
    let ev : Module.Dual K V →ₗ[K] K := LinearMap.applyₗ (bV lastIdx)
    have hsurj : Function.Surjective ev := fun c =>
      ⟨c • bD lastIdx, by simp [ev, bD, Basis.dualBasis_apply_self]⟩
    have hrr := LinearMap.finrank_range_add_finrank_ker ev
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, Subspace.dual_finrank_eq] at hrr
    change 1 + Module.finrank K W_sub = d at hrr
    omega
  let dirs_sub : Finset (Direction K V) := Finset.univ.filter (fun f : Direction K V => f.rep ∈ W_sub)
  have hcard_sub : dirs_sub.card = Nproj (Fintype.card K) (d - 1) := by
    rw [card_directions_in_submodule W_sub, hW_fin]
  have hne_sub : dirs_sub.Nonempty := by
    rw [← Finset.card_pos, hcard_sub]
    have h1 : 1 ≤ Nproj (Fintype.card K) (d - 1) := by
      calc 1 = Nproj (Fintype.card K) 1 := (Nproj_one hq).symm
        _ ≤ Nproj (Fintype.card K) (d - 1) := Nproj_mono hq (by omega)
    omega
  by_cases hq3 : Fintype.card K ≤ 3
  · -- Case 1: q ∈ {2, 3} ⇒ B(d, q) = N_{d-1}(q); use rank-deficient dirs_sub!
    have hB_eq : unflippedThreshold d (Fintype.card K) = Nproj (Fintype.card K) (d - 1) := by
      simp [unflippedThreshold, hq3]
    have hr_lt : Module.finrank K (spanDirs dirs_sub) < d := by
      have hle : spanDirs dirs_sub ≤ W_sub := by
        rw [spanDirs, Submodule.span_le]
        intro f hf
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hf) with ⟨dir, hdir, rfl⟩
        exact (Finset.mem_filter.mp hdir).2
      calc Module.finrank K (spanDirs dirs_sub) ≤ Module.finrank K W_sub := Submodule.finrank_mono hle
        _ = d - 1 := hW_fin
        _ < d := by omega
    obtain ⟨A, B, Φ, hA, _, hunf, hnot⟩ := nonrigid_of_rank_deficient hAdm hne_sub hr_lt
    exact ⟨A, B, Φ, by rw [hA, hcard_sub, hB_eq], hunf, hnot⟩
  · have hq4 : 4 ≤ Fintype.card K := by omega
    by_cases hsq_case : d = 3 ∧ 9 ≤ Fintype.card K ∧ (Nat.sqrt (Fintype.card K)) ^ 2 = Fintype.card K
    · rcases hsq_case with ⟨hd3_eq, hq9, hsq⟩
      have hB_eq : unflippedThreshold d (Fintype.card K) = Fintype.card K + Nat.sqrt (Fintype.card K) + 1 := by
        simp [unflippedThreshold, show ¬ Fintype.card K ≤ 3 by omega, hd3_eq, hq9, hsq]
      obtain ⟨A, B, Φ, hcard, hunf, hnot⟩ := attainment_d3_sq hAdm hd3_eq hq9 hsq
      exact ⟨A, B, Φ, by rw [hcard, hB_eq], hunf, hnot⟩
    · -- Case 3: q ≥ 4 and NOT (d = 3 ∧ q = s^2 ≥ 9) ⇒ B(d, q) = N_{d-1}(q) + 1;
      -- retain dirs_sub ∪ {[bD lastIdx]}! (splits into rank-(d-1) component + coloop [bD lastIdx]!)
      have hB_eq : unflippedThreshold d (Fintype.card K) = Nproj (Fintype.card K) (d - 1) + 1 := by
        simp [unflippedThreshold, show ¬ Fintype.card K ≤ 3 by omega, hsq_case]
      let d_last : Direction K V := Projectivization.mk K (bD lastIdx) (bD.ne_zero lastIdx)
      have hd_last_not : d_last ∉ dirs_sub := by
        simp only [dirs_sub, Finset.mem_filter, Finset.mem_univ, true_and, W_sub, LinearMap.mem_ker,
          LinearMap.applyₗ_apply_apply]
        obtain ⟨c, hc⟩ := Direction.exists_unit_smul_rep (bD.ne_zero lastIdx) (d := d_last) rfl
        intro h0
        have h1 := congrFun (congrArg DFunLike.coe hc) (bV lastIdx)
        simp only [Units.smul_def, LinearMap.smul_apply, smul_eq_mul, h0, mul_zero,
          bD, Basis.dualBasis_apply_self] at h1
        exact one_ne_zero h1.symm
      let dirs_split : Finset (Direction K V) := insert d_last dirs_sub
      have hcard_split : dirs_split.card = Nproj (Fintype.card K) (d - 1) + 1 := by
        rw [Finset.card_insert_of_not_mem hd_last_not, hcard_sub]
      have hne_split : dirs_split.Nonempty := ⟨d_last, Finset.mem_insert_self _ _⟩
      have hdual_ne : ∀ {i j : Fin d}, i ≠ j → bD i (bV j) = 0 := fun {i j} hij => by
        rw [bV.dualBasis_apply, bV.repr_self, Finsupp.single_eq_of_ne (Ne.symm hij)]
      -- Basis B_dir := [bD i] lies in dirs_split (for i ≠ lastIdx, bD i ∈ W_sub; for i = lastIdx, d_last!)
      let B_dir : Fin d → Direction K V := fun i => Projectivization.mk K (bD i) (bD.ne_zero i)
      have hB_mem : ∀ i : Fin d, B_dir i ∈ dirs_split := by
        intro i
        by_cases hi : i = lastIdx
        · subst hi; exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          simp only [dirs_sub, Finset.mem_filter, Finset.mem_univ, true_and, W_sub, LinearMap.mem_ker,
            LinearMap.applyₗ_apply_apply]
          obtain ⟨c, hc⟩ := Direction.exists_unit_smul_rep (bD.ne_zero i) (d := B_dir i) rfl
          have h1 := congrFun (congrArg DFunLike.coe hc) (bV lastIdx)
          simp only [Units.smul_def, LinearMap.smul_apply, smul_eq_mul] at h1
          rw [hdual_ne hi] at h1
          exact (mul_eq_zero.mp h1).resolve_left (Units.ne_zero c)
      have hB_li : LinearIndependent K (fun i : Fin d => (B_dir i).rep) := by
        have hex_u : ∀ i : Fin d, ∃ u : Kˣ, (u : K) • bD i = (B_dir i).rep := fun i => by
          obtain ⟨c, hc⟩ := Direction.exists_unit_smul_rep (bD.ne_zero i) (d := B_dir i) rfl
          exact ⟨c⁻¹, by rw [← Units.smul_def, ← hc, inv_smul_smul]⟩
        let u : Fin d → Kˣ := fun i => Classical.choose (hex_u i)
        have hu : (fun i : Fin d => (B_dir i).rep) = fun i => u i • bD i := by
          ext i x; exact congrFun (congrArg DFunLike.coe (Classical.choose_spec (hex_u i)).symm) x
        rw [hu]
        exact bD.linearIndependent.units_smul u
      have hB_span : Submodule.span K (Set.range (fun i : Fin d => (B_dir i).rep)) = spanDirs dirs_split := by
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (hB_mem i)))
        · have htop : Submodule.span K (Set.range (fun i : Fin d => (B_dir i).rep)) = ⊤ :=
            Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hB_li, Fintype.card_fin, Subspace.dual_finrank_eq])
          rw [htop]; exact le_top
      -- Prove lastIdx is a coloop in supportGraph B_dir hB_li hB_span!
      have hcoloop : ∀ j : Fin d,
          (supportGraph B_dir hB_li hB_span).connectedComponentMk j =
            (supportGraph B_dir hB_li hB_span).connectedComponentMk lastIdx → j = lastIdx := by
        -- No edge in supportGraph is incident to lastIdx!
        have hno_adj : ∀ k : Fin d, ¬ (supportGraph B_dir hB_li hB_span).Adj lastIdx k := by
          rintro k ⟨hne_lk, f, hf, hfl, hfk⟩
          rcases Finset.mem_insert.mp hf with rfl | hf_sub
          · -- f = d_last = B_dir lastIdx has support {lastIdx}, so coord at k ≠ lastIdx is 0!
            have hrep := rep_eq_sum_retainedCoord B_dir hB_li hB_span d_last hf
            have hdiff : ∑ i : Fin d,
                (retainedCoord B_dir hB_li hB_span d_last hf i -
                  (if i = lastIdx then (1 : K) else 0)) • (B_dir i).rep = 0 := by
              have hsub : ∑ i : Fin d,
                  (retainedCoord B_dir hB_li hB_span d_last hf i -
                    (if i = lastIdx then (1 : K) else 0)) • (B_dir i).rep =
                  (∑ i : Fin d, retainedCoord B_dir hB_li hB_span d_last hf i • (B_dir i).rep) -
                    ∑ i : Fin d, (if i = lastIdx then (1 : K) else 0) • (B_dir i).rep := by
                rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun i _ => by ext x; simp [sub_mul]; split_ifs <;> simp
              have h1 : ∑ i : Fin d, (if i = lastIdx then (1 : K) else 0) • (B_dir i).rep = d_last.rep := by
                rw [Finset.sum_eq_single lastIdx]
                · rw [if_pos rfl, one_smul]
                · intro i _ hi; rw [if_neg hi, zero_smul]
                · intro h; exact absurd (Finset.mem_univ _) h
              rw [hsub, ← hrep, h1, sub_self]
            have h0 := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hB_li _ hdiff k)
            rw [if_neg hne_lk.symm] at h0
            exact hfk h0
          · -- f ∈ dirs_sub ⇒ f.rep (bV lastIdx) = 0 ⇒ coord at lastIdx is 0!
            have hf0 : f.rep (bV lastIdx) = 0 := (Finset.mem_filter.mp hf_sub).2
            have hrep := congrFun (congrArg DFunLike.coe (rep_eq_sum_retainedCoord B_dir hB_li hB_span f hf)) (bV lastIdx)
            rw [hf0, LinearMap.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single lastIdx] at hrep
            · simp only [LinearMap.smul_apply, smul_eq_mul] at hrep
              have hne_Bl : (B_dir lastIdx).rep (bV lastIdx) ≠ 0 := by
                obtain ⟨c, hc⟩ := Direction.exists_unit_smul_rep (bD.ne_zero lastIdx) (d := B_dir lastIdx) rfl
                intro h0
                have h1 := congrFun (congrArg DFunLike.coe hc) (bV lastIdx)
                simp only [Units.smul_def, LinearMap.smul_apply, smul_eq_mul, h0, mul_zero,
                  bD, Basis.dualBasis_apply_self] at h1
                exact one_ne_zero h1.symm
              exact hfl ((mul_eq_zero.mp hrep.symm).resolve_right hne_Bl)
            · intro i _ hi
              simp only [LinearMap.smul_apply, smul_eq_mul]
              obtain ⟨c, hc⟩ := Direction.exists_unit_smul_rep (bD.ne_zero i) (d := B_dir i) rfl
              have h1 := congrFun (congrArg DFunLike.coe hc) (bV lastIdx)
              simp only [Units.smul_def, LinearMap.smul_apply, smul_eq_mul] at h1
              rw [hdual_ne hi] at h1
              rw [(mul_eq_zero.mp h1).resolve_left (Units.ne_zero c), mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
        intro j hcomp
        have hreach : (supportGraph B_dir hB_li hB_span).Reachable lastIdx j :=
          SimpleGraph.ConnectedComponent.eq.mp hcomp.symm
        obtain ⟨w⟩ := hreach
        cases w with
        | nil => rfl
        | cons hadj _ => exact absurd hadj (hno_adj _)
      obtain ⟨S⟩ := exists_adaptedSystem B_dir hB_mem hB_li hB_span
      by_cases hq5 : 5 ≤ Fintype.card K
      · obtain ⟨A, B', Φ, hA, _, hunf, hnot⟩ :=
          nonrigid_of_coloop_card_ge_five hAdm hq5 hne_split S rfl lastIdx hcoloop
        exact ⟨A, B', Φ, by rw [hA, hcard_split, hB_eq], hunf, hnot⟩
      · -- q = 4 (nonprime!) with disconnected components lastIdx and 0!
        have hq4_eq : Fintype.card K = 4 := by omega
        have hnp : ¬ Nat.Prime (Fintype.card K) := by rw [hq4_eq]; decide
        let i0 : Fin d := ⟨0, by omega⟩
        have hdisc : (supportGraph B_dir hB_li hB_span).connectedComponentMk i0 ≠
            (supportGraph B_dir hB_li hB_span).connectedComponentMk lastIdx := by
          intro heq
          have := hcoloop i0 heq
          have : (0 : ℕ) = d - 1 := congrArg Fin.val this
          omega
        obtain ⟨A, B', Φ, hA, hunf, hnot⟩ :=
          nonrigid_of_disconnected_nonprime hAdm hnp hne_split S rfl i0 lastIdx hdisc
        exact ⟨A, B', Φ, by rw [hA, hcard_split, hB_eq], hunf, hnot⟩

end ThresholdAttainment

end AffineRigidity
