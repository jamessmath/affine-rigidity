import AffineRigidity.Recovery

set_option linter.unusedSectionVars false

/-!
# Lemmas 3.2 (Detection) and 3.3 (Pair Obstruction) (`Affine_Rigidity_v2_1.pdf`)

Formalizes:
* **Lemma 3.2 (Detection)**: If `i ∈ S` (flipped) has refill `a = t_i`, then for every
  `h ∈ D_A`, `h(a) ≠ 0` implies `h ∈ S` and `h(t_h) = h(a)`.
* **Lemma 3.3 (Pair Obstruction)**:
  1. If `i, j ∈ S` have distinct refills `a = t_i ≠ t_j = b`, then `[j(a) = 0] + [i(b) = 0] = 1`.
  2. When `j(a) = 0` and `i(b) ≠ 0`, every `h ∈ D_A` with `h(a) ≠ 0` satisfies `h(b) = h(a)`
     (and hence `h(b) ≠ 0`, yielding the strict nesting step `A(a) ⊊ A(b)`).

Covers the full admissible regime `(q ≥ 3 ∧ d ≥ 3) ∨ (q = 2 ∧ d ≥ 4)`.
-/

namespace AffineRigidity

open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V] [DecidableEq V]
variable {A B : Presentation K V}

/-- Auxiliary lemma for Lemma 3.2: if `i ∈ S` and `h ≠ i` has an intact block `H_{h, c}`
    mapping to an intact block in target direction `ρ(h)`, then `t_i ∉ H_{h, c}`. -/
private lemma refill_not_mem_intact_of_map_intact (Φ : BlockIso A B) (hAdm : Admissible K V)
    {i h : Direction K V} (hi : i ∈ A.dirs) (hh : h ∈ A.dirs) (hne : h ≠ i)
    (hfl : Φ.isFlipped i) {c b : Kˣ}
    (hmap : Φ.mapBlock (intactBlock h c) = intactBlock (Φ.dirMap hAdm h) b) :
    h.rep (A.refill i).val ≠ (c : K) := by
  have hpi : Φ.mapBlock (A.padded i) =
      intactBlock (Φ.dirMap hAdm i) (B.refillUnit (Φ.dirMap hAdm i) (Φ.dirMap_mem hAdm hi)) :=
    (Φ.isFlipped_iff hAdm hi).mp hfl
  have hne' : Φ.dirMap hAdm i ≠ Φ.dirMap hAdm h :=
    fun heq => hne (Φ.dirMap_injOn hAdm hi hh heq).symm
  have hcard1 : (A.padded i ∩ intactBlock h c).card = mParam K V := by
    rw [← Φ.card_mapBlock_inter, hpi, hmap, card_intactBlock_inter_intactBlock hne']
  have hcard2 := card_paddedBlock_inter_intactBlock hne.symm (A.refill_admissible i hi) c
  rw [Presentation.padded] at hcard1
  rw [hcard1] at hcard2
  intro heq
  rw [if_pos heq] at hcard2
  omega

/-- **Lemma 3.2 (Detection)**: If `i ∈ S` has refill `a = t_i`, then for every `h ∈ D_A`,
    `h(a) ≠ 0` implies `h ∈ S` and `h(t_h) = h(a)`. -/
theorem detection (Φ : BlockIso A B) (hAdm : Admissible K V)
    {i h : Direction K V} (hi : i ∈ A.dirs) (hh : h ∈ A.dirs)
    (hfl : Φ.isFlipped i) (hdet : h.rep (A.refill i).val ≠ 0) :
    Φ.isFlipped h ∧ h.rep (A.refill h).val = h.rep (A.refill i).val := by
  by_cases hhi : h = i
  · subst hhi
    exact ⟨hfl, rfl⟩
  · set c₀ : Kˣ := Units.mk0 (h.rep (A.refill i).val) hdet
    have hc₀_eq : c₀ = A.refillUnit h hh := by
      by_contra hcenter
      obtain ⟨b, _, hmap⟩ := Φ.mapBlock_center hAdm hh hcenter
      have hne_val := refill_not_mem_intact_of_map_intact Φ hAdm hi hh hhi hfl hmap
      exact hne_val rfl
    have heval : h.rep (A.refill h).val = h.rep (A.refill i).val := by
      have := congrArg Units.val hc₀_eq
      simpa [c₀, Presentation.refillUnit] using this.symm
    refine ⟨?_, heval⟩
    by_contra hnf
    have hmap := Φ.mapBlock_endpointIntact_of_not_isFlipped hAdm hh hnf
    have hne_val := refill_not_mem_intact_of_map_intact Φ hAdm hi hh hhi hfl hmap
    exact hne_val (by simpa [Presentation.refillUnit] using heval.symm)

/-- **Lemma 3.3 (Pair Obstruction, Part 1)**: If `i, j ∈ S` have distinct refills
    `a = t_i ≠ t_j = b`, then `[j(a) = 0] + [i(b) = 0] = 1`. -/
theorem pair_obstruction_eq (Φ : BlockIso A B) (hAdm : Admissible K V)
    {i j : Direction K V} (hi : i ∈ A.dirs) (hj : j ∈ A.dirs)
    (hfi : Φ.isFlipped i) (hfj : Φ.isFlipped j)
    (hne_t : A.refill i ≠ A.refill j) :
    (if j.rep (A.refill i).val = 0 then 1 else 0) +
      (if i.rep (A.refill j).val = 0 then 1 else 0) = 1 := by
  have hij : i ≠ j := fun h => hne_t (congrArg A.refill h)
  have hpi := (Φ.isFlipped_iff hAdm hi).mp hfi
  have hpj := (Φ.isFlipped_iff hAdm hj).mp hfj
  have hij' : Φ.dirMap hAdm i ≠ Φ.dirMap hAdm j :=
    fun heq => hij (Φ.dirMap_injOn hAdm hi hj heq)
  have hcard1 : (A.padded i ∩ A.padded j).card = mParam K V := by
    rw [← Φ.card_mapBlock_inter, hpi, hpj]
    exact card_intactBlock_inter_intactBlock hij' _ _
  have hcard2 := card_paddedBlock_inter_paddedBlock_of_ne hij
    (A.refill_admissible i hi) (A.refill_admissible j hj) hne_t
  rw [Presentation.padded, Presentation.padded] at hcard1
  rw [hcard1] at hcard2
  have hm : 3 ≤ mParam K V := three_le_mParam hAdm
  omega

/-- Equivalent disjunction form of the pair obstruction equation. -/
lemma pair_obstruction_dichotomy (Φ : BlockIso A B) (hAdm : Admissible K V)
    {i j : Direction K V} (hi : i ∈ A.dirs) (hj : j ∈ A.dirs)
    (hfi : Φ.isFlipped i) (hfj : Φ.isFlipped j)
    (hne_t : A.refill i ≠ A.refill j) :
    (j.rep (A.refill i).val = 0 ∧ i.rep (A.refill j).val ≠ 0) ∨
    (j.rep (A.refill i).val ≠ 0 ∧ i.rep (A.refill j).val = 0) := by
  have h := pair_obstruction_eq Φ hAdm hi hj hfi hfj hne_t
  by_cases h1 : j.rep (A.refill i).val = 0 <;> by_cases h2 : i.rep (A.refill j).val = 0
  · simp [h1, h2] at h
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · simp [h1, h2] at h

/-- Helper: map of triple intersection equals triple intersection of images. -/
private lemma card_mapBlock_inter₃ (Φ : BlockIso A B) (b₁ b₂ b₃ : Finset (Nonzero V)) :
    (Φ.mapBlock b₁ ∩ Φ.mapBlock b₂ ∩ Φ.mapBlock b₃).card = (b₁ ∩ b₂ ∩ b₃).card := by
  rw [← Φ.mapBlock_inter, ← Φ.mapBlock_inter, Φ.card_mapBlock]

/-- When `q ≥ 3`, every direction in `A.dirs` admits at least one center unit. -/
private lemma exists_centerUnit_of_three_le_card (hq : 3 ≤ Fintype.card K)
    {d : Direction K V} (hd : d ∈ A.dirs) :
    ∃ c : Kˣ, A.isCenterUnit d hd c := by
  have hcard : 2 ≤ Fintype.card Kˣ := by
    rw [Fintype.card_units]
    omega
  have hne : ∃ c : Kˣ, c ≠ A.refillUnit d hd :=
    Fintype.exists_ne_of_one_lt_card (by omega) (A.refillUnit d hd)
  exact hne

/-- **Lemma 3.3 (Pair Obstruction, Part 2)**: If `i, j ∈ S` have distinct refills
    `a = t_i ≠ t_j = b` with `j(a) = 0` and `i(b) ≠ 0`, then every `h ∈ D_A` with
    `h(a) ≠ 0` satisfies `h(b) = h(a)`. -/
theorem pair_obstruction_nesting (Φ : BlockIso A B) (hAdm : Admissible K V)
    {i j h : Direction K V} (hi : i ∈ A.dirs) (hj : j ∈ A.dirs) (hh : h ∈ A.dirs)
    (hfi : Φ.isFlipped i) (hfj : Φ.isFlipped j)
    (hne_t : A.refill i ≠ A.refill j)
    (hja : j.rep (A.refill i).val = 0) (hib : i.rep (A.refill j).val ≠ 0)
    (hha : h.rep (A.refill i).val ≠ 0) :
    h.rep (A.refill j).val = h.rep (A.refill i).val := by
  by_cases hhb : h.rep (A.refill j).val = 0
  · exfalso
    -- Step 1: Extract flippedness of h, distinctness of i, j, h and a, b, c
    obtain ⟨hfh, hhc_eq⟩ := detection Φ hAdm hi hh hfi hha
    have hhc_ne : h.rep (A.refill h).val ≠ 0 := A.refill_admissible h hh
    have hij : i ≠ j := fun heq => hne_t (congrArg A.refill heq)
    have hhj : h ≠ j := fun heq => hha (heq ▸ hja)
    have hhi : h ≠ i := fun heq => hib (heq ▸ hhb)
    have hcb : A.refill h ≠ A.refill j := fun heq => hhc_ne (heq ▸ hhb)
    have hca : A.refill h ≠ A.refill i := by
      intro heq
      have hp := pair_obstruction_eq Φ hAdm hh hj hfh hfj hcb
      rw [heq, hja, hhb] at hp
      simp at hp
    -- Step 2: Pair equations for (i, h) and (j, h) give i(c) = 0 and j(c) ≠ 0
    have hic : i.rep (A.refill h).val = 0 := by
      have hp := pair_obstruction_eq Φ hAdm hi hh hfi hfh hca.symm
      rw [if_neg hha] at hp
      by_contra hne
      rw [if_neg hne] at hp
      omega
    have hjc : j.rep (A.refill h).val ≠ 0 := by
      have hp := pair_obstruction_eq Φ hAdm hj hh hfj hfh hcb.symm
      rw [if_pos hhb] at hp
      intro h0
      rw [if_pos h0] at hp
      omega
    -- Step 3: P_i ∩ P_j ∩ P_h = (ker i ∩ ker j ∩ ker h) \ {0}
    have hinter_eq : A.padded i ∩ A.padded j ∩ A.padded h =
        puncturedKer i ∩ puncturedKer j ∩ puncturedKer h := by
      ext x
      simp only [Presentation.padded, paddedBlock, puncturedKer, Finset.mem_inter,
        Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨rfl | hxi, hxj⟩, hxh⟩
        · rcases hxh with hca' | hha'
          · exact absurd hca'.symm hca
          · exact absurd hha' hha
        · rcases hxj with rfl | hxj'
          · exact absurd hxi hib
          · rcases hxh with rfl | hxh'
            · exact absurd hxj' hjc
            · exact ⟨⟨hxi, hxj'⟩, hxh'⟩
      · rintro ⟨⟨hxi, hxj⟩, hxh⟩
        exact ⟨⟨Or.inr hxi, Or.inr hxj⟩, Or.inr hxh⟩
    -- Step 4: Compare source cardinality q^(d - r) - 1 with target cardinality in {0, q^(d - r')}
    set r := Module.finrank K (LinearMap.range (tripleEval i j h))
    set i' := Φ.dirMap hAdm i
    set j' := Φ.dirMap hAdm j
    set h' := Φ.dirMap hAdm h
    set r' := Module.finrank K (LinearMap.range (tripleEval i' j' h'))
    have hr : r = 2 ∨ r = 3 := tripleEval_rank_eq_two_or_three hij
    have hi'j' : i' ≠ j' := fun heq => hij (Φ.dirMap_injOn hAdm hi hj heq)
    have hr' : r' = 2 ∨ r' = 3 := tripleEval_rank_eq_two_or_three hi'j'
    have hsrc_card : (A.padded i ∩ A.padded j ∩ A.padded h).card =
        (Fintype.card K) ^ (Module.finrank K V - r) - 1 := by
      rw [hinter_eq]
      exact card_triple_puncturedKer i j h
    have hpi := (Φ.isFlipped_iff hAdm hi).mp hfi
    have hpj := (Φ.isFlipped_iff hAdm hj).mp hfj
    have hph := (Φ.isFlipped_iff hAdm hh).mp hfh
    have htgt_card : (A.padded i ∩ A.padded j ∩ A.padded h).card = 0 ∨
        (A.padded i ∩ A.padded j ∩ A.padded h).card =
          (Fintype.card K) ^ (Module.finrank K V - r') := by
      rw [← card_mapBlock_inter₃ Φ, hpi, hpj, hph]
      exact card_triple_intactBlock_eq_zero_or_pow i' j' h' _ _ _
    rw [hsrc_card] at htgt_card
    -- Step 5: Split on the admissible regime
    have hAdm' := hAdm
    rcases hAdm' with ⟨hq3, hd3⟩ | ⟨hq2, hd4⟩
    · -- Case q ≥ 3, d ≥ 3
      rcases hr with hr2 | hr3
      · -- Subcase r = 2: 0 < q^(d-3) < q^(d-2) - 1 < q^(d-2)
        rw [hr2] at htgt_card
        have hd2_eq : Module.finrank K V - 2 = (Module.finrank K V - 3) + 1 := by omega
        have hq_pow_ge : 1 ≤ (Fintype.card K) ^ (Module.finrank K V - 3) :=
          Nat.one_le_pow _ _ Fintype.card_pos
        have hq_pow2 : (Fintype.card K) ^ (Module.finrank K V - 2) =
            (Fintype.card K) * (Fintype.card K) ^ (Module.finrank K V - 3) := by
          rw [hd2_eq, pow_succ']
        have hge3 : 3 * (Fintype.card K) ^ (Module.finrank K V - 3) ≤
            (Fintype.card K) ^ (Module.finrank K V - 2) := by
          rw [hq_pow2]
          exact Nat.mul_le_mul_right _ hq3
        rcases htgt_card with h0 | hpow
        · omega
        · rcases hr' with hr'2 | hr'3
          · rw [hr'2] at hpow
            omega
          · rw [hr'3] at hpow
            omega
      · -- Subcase r = 3: choose one center in each of i, j, h to force target rank r' = 3
        obtain ⟨ci, hci⟩ := exists_centerUnit_of_three_le_card (A := A) hq3 hi
        obtain ⟨cj, hcj⟩ := exists_centerUnit_of_three_le_card (A := A) hq3 hj
        obtain ⟨ch, hch⟩ := exists_centerUnit_of_three_le_card (A := A) hq3 hh
        obtain ⟨ci', _, hmap_i⟩ := Φ.mapBlock_center hAdm hi hci
        obtain ⟨cj', _, hmap_j⟩ := Φ.mapBlock_center hAdm hj hcj
        obtain ⟨ch', _, hmap_h⟩ := Φ.mapBlock_center hAdm hh hch
        have hcenter_src : (intactBlock i ci ∩ intactBlock j cj ∩ intactBlock h ch).card =
            (Fintype.card K) ^ (Module.finrank K V - 3) :=
          card_triple_intactBlock_of_rank_three hr3 ci cj ch
        have hcenter_tgt : (intactBlock i ci ∩ intactBlock j cj ∩ intactBlock h ch).card = 0 ∨
            (intactBlock i ci ∩ intactBlock j cj ∩ intactBlock h ch).card =
              (Fintype.card K) ^ (Module.finrank K V - r') := by
          rw [← card_mapBlock_inter₃ Φ, hmap_i, hmap_j, hmap_h]
          exact card_triple_intactBlock_eq_zero_or_pow i' j' h' ci' cj' ch'
        rw [hcenter_src] at hcenter_tgt
        have hpos : 0 < (Fintype.card K) ^ (Module.finrank K V - 3) :=
          pow_pos Fintype.card_pos _
        have hr'3 : r' = 3 := by
          rcases hcenter_tgt with h0 | hpow
          · omega
          · rcases hr' with hr'2 | hr'3
            · rw [hr'2] at hpow
              have hd2_eq : Module.finrank K V - 2 = (Module.finrank K V - 3) + 1 := by omega
              rw [hd2_eq, pow_succ'] at hpow
              nlinarith
            · exact hr'3
        -- Now r' = 3 forces |Φ(P_i) ∩ Φ(P_j) ∩ Φ(P_h)| = q^(d - 3), contradicting q^(d - 3) - 1
        have hend_card : (A.padded i ∩ A.padded j ∩ A.padded h).card =
            (Fintype.card K) ^ (Module.finrank K V - 3) := by
          rw [← card_mapBlock_inter₃ Φ, hpi, hpj, hph]
          exact card_triple_intactBlock_of_rank_three hr'3 _ _ _
        rw [hsrc_card, hr3] at hend_card
        omega
    · -- Case q = 2, d ≥ 4: parity contradiction (2^(d-r) - 1 is odd, 0 and 2^(d-r') are even)
      rw [hq2] at htgt_card
      have hdr_pos : 1 ≤ Module.finrank K V - r := by omega
      have hdr'_pos : 1 ≤ Module.finrank K V - r' := by omega
      have heven_src : Even (2 ^ (Module.finrank K V - r)) := by
        have h1 : Module.finrank K V - r = (Module.finrank K V - r - 1) + 1 := by omega
        rw [h1, pow_succ']
        exact even_two_mul _
      have heven_tgt : Even (2 ^ (Module.finrank K V - r')) := by
        have h1 : Module.finrank K V - r' = (Module.finrank K V - r' - 1) + 1 := by omega
        rw [h1, pow_succ']
        exact even_two_mul _
      have hsrc_ge1 : 1 ≤ 2 ^ (Module.finrank K V - r) := Nat.one_le_pow _ _ (by norm_num)
      rcases heven_src with ⟨k, hk⟩
      rcases htgt_card with h0 | hpow
      · omega
      · rcases heven_tgt with ⟨k', hk'⟩
        omega
  · -- Case h(b) ≠ 0: immediate from Lemma 3.2 applied to i and j
    have h1 := (detection Φ hAdm hi hh hfi hha).2
    have h2 := (detection Φ hAdm hj hh hfj hhb).2
    exact h2.symm.trans h1

/-- Corollary (Strict Nesting Step): If `i, j ∈ S` have distinct refills `a = t_i ≠ t_j = b`
    with `j(a) = 0` and `i(b) ≠ 0`, then `A(a) ⊊ A(b)`. -/
theorem detectionSupport_ssubset (Φ : BlockIso A B) (hAdm : Admissible K V)
    {i j : Direction K V} (hi : i ∈ A.dirs) (hj : j ∈ A.dirs)
    (hfi : Φ.isFlipped i) (hfj : Φ.isFlipped j)
    (hne_t : A.refill i ≠ A.refill j)
    (hja : j.rep (A.refill i).val = 0) (hib : i.rep (A.refill j).val ≠ 0) :
    A.detectionSupport (A.refill i) ⊂ A.detectionSupport (A.refill j) := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro h hh
    simp only [Presentation.detectionSupport, Finset.mem_filter] at hh ⊢
    refine ⟨hh.1, ?_⟩
    rw [pair_obstruction_nesting Φ hAdm hi hj hh.1 hfi hfj hne_t hja hib hh.2]
    exact hh.2
  · intro heq
    have hj_mem : j ∈ A.detectionSupport (A.refill j) := by
      simp [Presentation.detectionSupport, hj, A.refill_admissible j hj]
    rw [← heq] at hj_mem
    simp only [Presentation.detectionSupport, Finset.mem_filter] at hj_mem
    exact hj_mem.2 hja

end AffineRigidity
