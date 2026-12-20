import AffineRigidity.UnflippedClassification

set_option linter.unusedSectionVars false

/-!
# Independent Review Resolutions — Complete Theorem 4.4 & Lemma 4.1 Basis Independence

Explicitly resolves both formalization connections identified during independent review of
`AFFINE-LEAN-002`:

## Part A — Theorem 4.4: Complete Unordered `BlockIso` Equivalence & Exact Iso Count
1. `restrictNonzero`: restriction of a zero-fixing `Ψ : Equiv.Perm V` to `Nonzero V`.
2. `map_intactBlock_of_preservesPartitions` & `image_intactBlocks_of_preservesPartitions`:
   under `PreservesHyperplanePartitions`, every intact nonzero block `H_{d,a}` maps onto
   `H_{ρ d, u_d a}`, and the complete source intact block family maps onto the target family.
3. `admissible_padded_ne_intact`, `admissible_intact_eq_dir`, `admissible_padded_eq_iff`:
   separation between intact and padded blocks across the full admissible regime.
4. `preserves_blocks_iff_refill_eq`: complete equivalence between preserving the entire
   unordered block family `A.blocks` onto `B.blocks` and the refill condition
   `∀ d ∈ A.dirs, Ψ (A.refill d).val = (B.refill (ρ d)).val` — without assuming refill
   correspondence in the reverse implication.
5. `mkUnflippedBlockIso` & `mkShiftedCycleCompositeIso`: constructs the actual `BlockIso A B`
   and its composition `Ψ ∘ C` with a shifted cycle `C = shiftedCycleIso` on `C(A)`.
6. `QuotientInducesPartitions`: distinguishes arbitrary quotient bijections from quotient
   bijections inducing `ρ`, proves every compatible lift gives an actual `BlockIso`, and
   connects `card_compatibleLift` directly to the exact count of `BlockIso` lifts.

## Part B — Lemma 4.1: Link to `AdaptedSystem.compField` & Full Basis Independence
1. `compSpan`: the canonical subspace `W_c = span {B i | comp i = c} ≤ Dual K V`.
2. `rep_mem_compSpan_iff_support_in`: `d.rep ∈ compSpan B c` iff every nonzero `B`-coordinate
   of `d` lies in `c`.
3. `adaptedSystem_compField_eq_minimalField`: proves `S.compField c = minimalField T_c`
   directly linking `UnflippedClassification.AdaptedSystem.compField` and
   `AdaptedCoords.minimalField`.
4. `adaptedSystem_compField_indep_of_basis`: proves `S₁.compField c₁ = S₂.compField c₂`
   for ANY two retained bases `B₁, B₂` of `spanDirs dirs`, ANY two adapted systems `S₁, S₂`
   (arbitrary roots, spanning trees, and edge witnesses) whose components span the same
   subspace `compSpan B₁ c₁ = compSpan B₂ c₂`.
-/

namespace AffineRigidity

open scoped Classical

section ReviewResolutionA_Theorem44

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V] [DecidableEq V]

/-- Restriction of a zero-fixing permutation `Ψ : Equiv.Perm V` to `X = Nonzero V`. -/
def restrictNonzero (Ψ : Equiv.Perm V) (hΨ0 : Ψ 0 = 0) : Equiv.Perm (Nonzero V) where
  toFun x := ⟨Ψ x.val, fun h => x.property (Ψ.injective (h.trans hΨ0.symm))⟩
  invFun y := ⟨Ψ.symm y.val, fun h => y.property (by
    have := congrArg Ψ h; simpa [hΨ0] using this)⟩
  left_inv x := Subtype.ext (Ψ.symm_apply_apply x.val)
  right_inv y := Subtype.ext (Ψ.apply_symm_apply y.val)

@[simp] lemma restrictNonzero_val (Ψ : Equiv.Perm V) (hΨ0 : Ψ 0 = 0) (x : Nonzero V) :
    (restrictNonzero Ψ hΨ0 x).val = Ψ x.val := rfl

/-- Under `PreservesHyperplanePartitions`, every punctured kernel `ker d \ {0}` maps onto
    `ker (ρ d) \ {0}`. -/
lemma map_puncturedKer_of_preservesPartitions {dirs dirs' : Finset (Direction K V)}
    {Ψ : Equiv.Perm V} {ρ : Direction K V → Direction K V}
    (hpres : PreservesHyperplanePartitions Ψ dirs dirs' ρ)
    {d : Direction K V} (hd : d ∈ dirs) :
    (puncturedKer d).map (restrictNonzero Ψ hpres.1).toEmbedding = puncturedKer (ρ d) := by
  obtain ⟨u, hu0, heval⟩ := hpres.2.2 d hd
  ext y
  simp only [puncturedKer, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x, hx0, rfl⟩
    change (ρ d).rep (Ψ x.val) = 0
    rw [heval x.val, hx0, hu0]
  · intro hy0
    refine ⟨(restrictNonzero Ψ hpres.1).symm y, ?_, Equiv.apply_symm_apply _ y⟩
    have h1 := heval ((restrictNonzero Ψ hpres.1).symm y).val
    have h2 : Ψ ((restrictNonzero Ψ hpres.1).symm y).val = y.val := Ψ.apply_symm_apply y.val
    rw [h2, hy0] at h1
    exact u.injective (h1.symm.trans hu0.symm)

/-- **Phase 1A.1a**: Under `PreservesHyperplanePartitions`, every intact nonzero hyperplane block
    `H_{d, a}` (`a : Kˣ`) maps bijectively onto `H_{ρ d, u_d a}`. -/
theorem map_intactBlock_of_preservesPartitions {dirs dirs' : Finset (Direction K V)}
    {Ψ : Equiv.Perm V} {ρ : Direction K V → Direction K V}
    (hpres : PreservesHyperplanePartitions Ψ dirs dirs' ρ)
    {d : Direction K V} (hd : d ∈ dirs) :
    ∃ (u : Equiv.Perm K) (hu0 : u 0 = 0),
      ∀ a : Kˣ,
        (intactBlock d a).map (restrictNonzero Ψ hpres.1).toEmbedding =
          intactBlock (ρ d) (Units.mk0 (u a.val) (fun h => a.ne_zero (u.injective (h.trans hu0.symm)))) := by
  obtain ⟨u, hu0, heval⟩ := hpres.2.2 d hd
  refine ⟨u, hu0, fun a => ?_⟩
  ext y
  simp only [intactBlock, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply, Units.val_mk0]
  constructor
  · rintro ⟨x, hxa, rfl⟩
    change (ρ d).rep (Ψ x.val) = u a.val
    rw [heval x.val, hxa]
  · intro hy
    refine ⟨(restrictNonzero Ψ hpres.1).symm y, ?_, Equiv.apply_symm_apply _ y⟩
    have h1 := heval ((restrictNonzero Ψ hpres.1).symm y).val
    have h2 : Ψ ((restrictNonzero Ψ hpres.1).symm y).val = y.val := Ψ.apply_symm_apply y.val
    rw [h2, hy] at h1
    exact u.injective h1.symm

/-- **Phase 1A.1b**: Under `PreservesHyperplanePartitions`, the complete family of intact nonzero
    blocks in direction `d ∈ dirs` maps bijectively onto the complete family of intact nonzero
    blocks in direction `ρ d`. -/
theorem image_intactBlocks_of_preservesPartitions {dirs dirs' : Finset (Direction K V)}
    {Ψ : Equiv.Perm V} {ρ : Direction K V → Direction K V}
    (hpres : PreservesHyperplanePartitions Ψ dirs dirs' ρ)
    {d : Direction K V} (hd : d ∈ dirs) :
    (Finset.univ.image (fun a : Kˣ => intactBlock d a)).image
        (Finset.map (restrictNonzero Ψ hpres.1).toEmbedding) =
      Finset.univ.image (fun b : Kˣ => intactBlock (ρ d) b) := by
  obtain ⟨u, hu0, hmap⟩ := map_intactBlock_of_preservesPartitions hpres hd
  ext blk
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    have hua : u a.val ≠ 0 := fun h => a.ne_zero (u.injective (h.trans hu0.symm))
    exact ⟨Units.mk0 (u a.val) hua, (hmap a).symm⟩
  · rintro ⟨b, rfl⟩
    have hinv_ne : u.symm b.val ≠ 0 := fun h =>
      b.ne_zero (by have := congrArg u h; simp [hu0] at this)
    let a : Kˣ := Units.mk0 (u.symm b.val) hinv_ne
    refine ⟨intactBlock d a, ⟨a, rfl⟩, ?_⟩
    rw [hmap a]
    congr 1
    apply Units.ext
    simp [a]

/-- **Phase 1A.2a (Admissible Separation — Padded vs. Intact)**:
    Across the full admissible regime (`q ≥ 3, d ≥ 3` or `q = 2, d ≥ 4`), NO padded block
    `paddedBlock d₁ t` can ever equal ANY intact nonzero block `intactBlock d₂ b` (whether
    `d₁ = d₂` or `d₁ ≠ d₂`). -/
theorem admissible_padded_ne_intact (hAdm : Admissible K V)
    (d₁ d₂ : Direction K V) {t : Nonzero V} (ht : d₁.rep t.val ≠ 0) (b : Kˣ) :
    paddedBlock d₁ t ≠ intactBlock d₂ b := by
  intro heq
  by_cases hd : d₁ = d₂
  · subst hd
    -- puncturedKer d₁ is nonempty (card = q^(d-1) - 1 ≥ 7 > 0) and disjoint from intactBlock d₁ b
    have hcard_ker : (puncturedKer d₁).card = Fintype.card K ^ (Module.finrank K V - 1) - 1 :=
      card_puncturedKer d₁
    have hpos : 0 < (puncturedKer d₁).card := by
      rw [hcard_ker]
      have hqm : 2 ≤ Fintype.card K ^ (Module.finrank K V - 1) := by
        rcases hAdm with ⟨hq, hd3⟩ | ⟨hq, hd4⟩
        · calc 2 ≤ 3 ^ 2 := by norm_num
            _ ≤ Fintype.card K ^ (Module.finrank K V - 1) :=
              Nat.pow_le_pow_left hq _ |>.trans (Nat.pow_le_pow_right (by omega) (by omega))
        · rw [hq]
          calc 2 ≤ 2 ^ 3 := by norm_num
            _ ≤ 2 ^ (Module.finrank K V - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    have hx_in : x ∈ intactBlock d₁ b := by
      rw [← heq]; exact Finset.mem_insert_of_mem hx
    simp only [puncturedKer, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [intactBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hx_in
    exact b.ne_zero (hx_in.symm.trans hx)
  · -- For d₁ ≠ d₂, |P_{d₁} ∩ H_{d₂, b}| ≤ m + 1 < q * m = |H_{d₂, b}|
    have hinter := card_paddedBlock_inter_intactBlock hd ht b
    have hle : (paddedBlock d₁ t ∩ intactBlock d₂ b).card ≤ mParam K V + 1 := by
      rw [hinter]; split_ifs <;> omega
    rw [heq, Finset.inter_self, card_intactBlock] at hle
    have hlt : mParam K V + 1 < Fintype.card K ^ (Module.finrank K V - 1) := by
      have hm_eq : Fintype.card K ^ (Module.finrank K V - 1) = Fintype.card K * mParam K V := by
        unfold mParam
        have hd2 : 2 ≤ Module.finrank K V := by rcases hAdm with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
        rw [show Module.finrank K V - 1 = (Module.finrank K V - 2) + 1 by omega, pow_succ, mul_comm]
      rw [hm_eq]
      rcases hAdm with ⟨hq, hd3⟩ | ⟨hq, hd4⟩
      · have hm : 3 ≤ mParam K V := by
          unfold mParam
          calc 3 = 3 ^ 1 := by norm_num
            _ ≤ Fintype.card K ^ (Module.finrank K V - 2) :=
              (Nat.pow_le_pow_left hq _).trans (Nat.pow_le_pow_right (by omega) (by omega))
        nlinarith
      · have hm : 4 ≤ mParam K V := by
          unfold mParam; rw [hq]
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (Module.finrank K V - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [hq]; omega
    omega

/-- **Phase 1A.2b (Admissible Separation — Distinct Padded Blocks)**:
    Across the full admissible regime, `paddedBlock d₁ t₁ = paddedBlock d₂ t₂` forces
    `d₁ = d₂` and `t₁ = t₂`. -/
theorem admissible_padded_eq_iff (hAdm : Admissible K V)
    {d₁ d₂ : Direction K V} {t₁ t₂ : Nonzero V}
    (ht₁ : d₁.rep t₁.val ≠ 0) (ht₂ : d₂.rep t₂.val ≠ 0) :
    paddedBlock d₁ t₁ = paddedBlock d₂ t₂ ↔ d₁ = d₂ ∧ t₁ = t₂ := by
  constructor
  · intro heq
    have hd : d₁ = d₂ := by
      by_contra hne
      have hbounds := card_paddedBlock_inter_paddedBlock_bounds hne ht₁ ht₂
      have hle : (paddedBlock d₁ t₁ ∩ paddedBlock d₂ t₂).card ≤ mParam K V + 1 := hbounds.2
      rw [heq, Finset.inter_self, card_paddedBlock d₂ ht₂] at hle
      have hlt : mParam K V + 1 < Fintype.card K ^ (Module.finrank K V - 1) := by
        have hm_eq : Fintype.card K ^ (Module.finrank K V - 1) = Fintype.card K * mParam K V := by
          unfold mParam
          have hd2 : 2 ≤ Module.finrank K V := by rcases hAdm with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
          rw [show Module.finrank K V - 1 = (Module.finrank K V - 2) + 1 by omega, pow_succ, mul_comm]
        rw [hm_eq]
        rcases hAdm with ⟨hq, hd3⟩ | ⟨hq, hd4⟩
        · have hm : 3 ≤ mParam K V := by
            unfold mParam
            calc 3 = 3 ^ 1 := by norm_num
              _ ≤ Fintype.card K ^ (Module.finrank K V - 2) :=
                (Nat.pow_le_pow_left hq _).trans (Nat.pow_le_pow_right (by omega) (by omega))
          nlinarith
        · have hm : 4 ≤ mParam K V := by
            unfold mParam; rw [hq]
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (Module.finrank K V - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [hq]; omega
      omega
    subst hd
    refine ⟨rfl, ?_⟩
    have hmem : t₁ ∈ paddedBlock d₁ t₂ := heq ▸ Finset.mem_insert_self t₁ (puncturedKer d₁)
    rcases Finset.mem_insert.mp hmem with rfl | hker
    · rfl
    · exfalso
      simp only [puncturedKer, Finset.mem_filter, Finset.mem_univ, true_and] at hker
      exact ht₁ hker
  · rintro ⟨rfl, rfl⟩; rfl

/-- **Phase 1A.3 (Theorem 4.4(1) — Complete Unordered Block-Family Equivalence)**:
    Under `Admissible K V` and `PreservesHyperplanePartitions Ψ A.dirs B.dirs ρ`, the restriction
    `ΨX = restrictNonzero Ψ hpres.1` maps the **entire unordered block family** `A.blocks` onto
    `B.blocks` if and only if `Ψ (A.refill d).val = (B.refill (ρ d)).val` for every `d ∈ A.dirs`.
    Notice the reverse direction (`⇒`) does NOT assume the refill correspondence or `dirMap = ρ`. -/
theorem preserves_blocks_iff_refill_eq (hAdm : Admissible K V)
    {A B : Presentation K V}
    (Ψ : Equiv.Perm V) (ρ : Direction K V → Direction K V)
    (hpres : PreservesHyperplanePartitions Ψ A.dirs B.dirs ρ) :
    A.blocks.image (Finset.map (restrictNonzero Ψ hpres.1).toEmbedding) = B.blocks ↔
      ∀ d ∈ A.dirs, Ψ (A.refill d).val = (B.refill (ρ d)).val := by
  let ΨX := restrictNonzero Ψ hpres.1
  constructor
  · intro hblks d hd
    -- Step 1: (A.padded d).map ΨX = paddedBlock (ρ d) (ΨX (A.refill d))
    have hker := map_puncturedKer_of_preservesPartitions hpres hd
    have hpad_eq : (A.padded d).map ΨX.toEmbedding = paddedBlock (ρ d) (ΨX (A.refill d)) := by
      ext y
      simp only [Presentation.padded, paddedBlock, Finset.mem_map, Finset.mem_insert,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨x, rfl | hx, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (hker ▸ Finset.mem_map.mpr ⟨x, hx, rfl⟩)
      · rintro (rfl | hy)
        · exact ⟨A.refill d, Or.inl rfl, rfl⟩
        · rw [← hker] at hy
          rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
          exact ⟨x, Or.inr hx, rfl⟩
    have ht_ne : (ρ d).rep (ΨX (A.refill d)).val ≠ 0 := by
      obtain ⟨u, hu0, heval⟩ := hpres.2.2 d hd
      change (ρ d).rep (Ψ (A.refill d).val) ≠ 0
      rw [heval]
      exact fun h => A.refill_admissible d hd (u.injective (h.trans hu0.symm))
    -- Step 2: This image block lies in B.blocks
    have hmemB : paddedBlock (ρ d) (ΨX (A.refill d)) ∈ B.blocks := by
      rw [← hpad_eq, ← hblks]
      exact Finset.mem_image.mpr ⟨A.padded d,
        Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_insert_self _ _⟩, rfl⟩
    rcases Finset.mem_biUnion.mp hmemB with ⟨d', hd', hblk'⟩
    simp only [Presentation.classBlocks, Finset.mem_insert, Finset.mem_image,
      Finset.mem_univ, true_and] at hblk'
    rcases hblk' with hpad' | ⟨b, hint'⟩
    · -- Separation of distinct padded blocks forces ρ d = d' and ΨX (A.refill d) = B.refill d'
      have hsep := (admissible_padded_eq_iff hAdm ht_ne (B.refill_admissible d' hd')).mp hpad'
      rcases hsep with ⟨hrd, href⟩
      rw [← hrd] at href
      exact congrArg Subtype.val href
    · -- Impossible: padded block cannot equal any intact block in the admissible regime
      exact absurd hint'.symm (admissible_padded_ne_intact hAdm (ρ d) d' ht_ne b)
  · intro href
    have hpad_map : ∀ d ∈ A.dirs, (A.padded d).map ΨX.toEmbedding = B.padded (ρ d) :=
      (fiber_lift_is_blockIso_iff Ψ ρ hpres).mpr href
    have hclass_map : ∀ d ∈ A.dirs,
        (A.classBlocks d).image (Finset.map ΨX.toEmbedding) = B.classBlocks (ρ d) := by
      intro d hd
      have hint := image_intactBlocks_of_preservesPartitions hpres hd
      simp only [Presentation.classBlocks, Finset.image_insert, hpad_map d hd]
      exact congrArg (insert (B.padded (ρ d))) hint
    ext blk
    simp only [Presentation.blocks, Finset.mem_image, Finset.mem_biUnion]
    constructor
    · rintro ⟨S, ⟨d, hd, hS⟩, rfl⟩
      refine ⟨ρ d, hpres.2.1.1 hd, ?_⟩
      rw [← hclass_map d hd]
      exact Finset.mem_image.mpr ⟨S, hS, rfl⟩
    · rintro ⟨d', hd', hblk⟩
      obtain ⟨d, hd, rfl⟩ := hpres.2.1.2.2 hd'
      rw [← hclass_map d hd] at hblk
      rcases Finset.mem_image.mp hblk with ⟨S, hS, rfl⟩
      exact ⟨S, ⟨d, hd, hS⟩, rfl⟩

/-- **Phase 1A.4 (Actual `BlockIso` Construction)**:
    Constructs the actual abstract `BlockIso A B` with underlying point bijection
    `restrictNonzero Ψ hpres.1` from `PreservesHyperplanePartitions` and refill equivariance. -/
def mkUnflippedBlockIso (hAdm : Admissible K V)
    {A B : Presentation K V}
    (Ψ : Equiv.Perm V) (ρ : Direction K V → Direction K V)
    (hpres : PreservesHyperplanePartitions Ψ A.dirs B.dirs ρ)
    (href : ∀ d ∈ A.dirs, Ψ (A.refill d).val = (B.refill (ρ d)).val) :
    BlockIso A B where
  toEquiv := restrictNonzero Ψ hpres.1
  map_blocks := (preserves_blocks_iff_refill_eq hAdm Ψ ρ hpres).mpr href

/-- The constructed `mkUnflippedBlockIso` is indeed unflipped (with recovered `dirMap = ρ`). -/
theorem mkUnflippedBlockIso_isUnflipped (hAdm : Admissible K V)
    {A B : Presentation K V}
    (Ψ : Equiv.Perm V) (ρ : Direction K V → Direction K V)
    (hpres : PreservesHyperplanePartitions Ψ A.dirs B.dirs ρ)
    (href : ∀ d ∈ A.dirs, Ψ (A.refill d).val = (B.refill (ρ d)).val) :
    (mkUnflippedBlockIso hAdm Ψ ρ hpres href).IsUnflippedIso := by
  let Φ := mkUnflippedBlockIso hAdm Ψ ρ hpres href
  show Φ.flippedDirs = ∅
  rw [Finset.eq_empty_iff_forall_not_mem]
  intro d hd_fl
  simp only [BlockIso.flippedDirs, Finset.mem_filter] at hd_fl
  rcases hd_fl with ⟨hd, hfl⟩
  have hpad : Φ.mapBlock (A.padded d) = B.padded (ρ d) :=
    (fiber_lift_is_blockIso_iff Ψ ρ hpres).mpr href d hd
  have hdir : Φ.dirMap hAdm d = ρ d := by
    have hmem : Φ.mapBlock (A.padded d) ∈ B.classBlocks (Φ.dirMap hAdm d) := by
      rcases Φ.dirMap_endpoints hAdm hd with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]; exact Finset.mem_insert_self _ _
      · rw [h1]; exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
    rw [hpad] at hmem
    simp only [Presentation.classBlocks, Finset.mem_insert, Finset.mem_image,
      Finset.mem_univ, true_and] at hmem
    rcases hmem with hp | ⟨b, hi⟩
    · exact ((admissible_padded_eq_iff hAdm (B.refill_admissible _ (hpres.2.1.1 hd))
        (B.refill_admissible _ (Φ.dirMap_mem hAdm hd))).mp hp).1.symm
    · exact absurd hi.symm (admissible_padded_ne_intact hAdm (ρ d) _ (B.refill_admissible _ (hpres.2.1.1 hd)) b)
  have hunf : Φ.isUnflipped d := by
    rw [Φ.isUnflipped_iff hAdm hd, hdir]
    exact hpad
  exact ((Φ.not_isFlipped_iff_isUnflipped hAdm hd).mpr hunf) hfl

/-- **Phase 1A.5 (Composition with Shifted Cycle `C` on Transported Source `C(A)`)**:
    Instantiating `preserves_blocks_iff_refill_eq` on `C(A) = A.transportByCycle hnd hne htype`
    and composing with `C = shiftedCycleIso A hnd hne htype`:
    1. A zero-fixing partition-preserving bijection `Ψ` (on `C(A).dirs = A.dirs` to `B.dirs`)
       makes `ΨX ∘ C` map `A.blocks` onto `B.blocks` iff `Ψ (C (A.refill d)).val = (B.refill (ρ d)).val`
       for all `d ∈ A.dirs`.
    2. Whenever that holds, `mkShiftedCycleCompositeIso` constructs the actual `BlockIso A B`
       with point map `(restrictNonzero Ψ hpres.1).trans ...` = `ΨX ∘ C`. -/
theorem preserves_blocks_composite_cycle_iff (hAdm : Admissible K V)
    {A B : Presentation K V}
    {rs : List (Nonzero V)} (hnd : rs.Nodup) (hne : rs ≠ [])
    (htype : SatisfiesHierarchyTyping A rs)
    (Ψ : Equiv.Perm V) (ρ : Direction K V → Direction K V)
    (hpres : PreservesHyperplanePartitions Ψ A.dirs B.dirs ρ) :
    A.blocks.image (Finset.map ((shiftedCycle hnd).trans (restrictNonzero Ψ hpres.1)).toEmbedding) =
        B.blocks ↔
      ∀ d ∈ A.dirs, Ψ (shiftedCycle hnd (A.refill d)).val = (B.refill (ρ d)).val := by
  let Ciso := shiftedCycleIso A hnd hne htype
  let AC := A.transportByCycle hnd hne htype
  have hCblks : A.blocks.image (Finset.map (shiftedCycle hnd).toEmbedding) = AC.blocks :=
    Ciso.map_blocks
  have himg_comp :
      A.blocks.image (Finset.map ((shiftedCycle hnd).trans (restrictNonzero Ψ hpres.1)).toEmbedding) =
        AC.blocks.image (Finset.map (restrictNonzero Ψ hpres.1).toEmbedding) := by
    rw [← hCblks, Finset.image_image]
    refine Finset.image_congr fun blk _ => ?_
    change Finset.map _ blk = Finset.map (restrictNonzero Ψ hpres.1).toEmbedding
      (Finset.map (shiftedCycle hnd).toEmbedding blk)
    rw [Finset.map_map]
    rfl
  rw [himg_comp]
  have hpresAC : PreservesHyperplanePartitions Ψ AC.dirs B.dirs ρ := hpres
  have hiff := preserves_blocks_iff_refill_eq hAdm (A := AC) (B := B) Ψ ρ hpresAC
  rw [hiff]
  constructor
  · intro h d hd
    have h1 := h d hd
    simpa [AC, Presentation.transportByCycle, shiftedCycle] using h1
  · intro h d hd
    have h1 := h d hd
    simpa [AC, Presentation.transportByCycle, shiftedCycle] using h1

/-- Actual composite `BlockIso A B` representing `Ψ ∘ C` on `A` via `C(A)`. -/
noncomputable def mkShiftedCycleCompositeIso (hAdm : Admissible K V)
    {A B : Presentation K V}
    {rs : List (Nonzero V)} (hnd : rs.Nodup) (hne : rs ≠ [])
    (htype : SatisfiesHierarchyTyping A rs)
    (Ψ : Equiv.Perm V) (ρ : Direction K V → Direction K V)
    (hpres : PreservesHyperplanePartitions Ψ A.dirs B.dirs ρ)
    (href : ∀ d ∈ A.dirs, Ψ (shiftedCycle hnd (A.refill d)).val = (B.refill (ρ d)).val) :
    BlockIso A B :=
  (shiftedCycleIso A hnd hne htype).trans
    (mkUnflippedBlockIso hAdm (A := A.transportByCycle hnd hne htype) (B := B) Ψ ρ hpres
      (fun d hd => by simpa [Presentation.transportByCycle, shiftedCycle] using href d hd))

/-- **Phase 1A.6 (Distinguishing Partition-Inducing Quotient Bijections)**:
    A quotient bijection `Ψbar : (V ⧸ R₀) ≃ (V ⧸ R₀')` *induces the hyperplane-partition
    correspondence* `ρ : dirs → dirs'` if `Ψbar 0 = 0`, `ρ` maps `dirs` bijectively onto `dirs'`,
    and for every `d ∈ dirs` there is a zero-fixing permutation `u : Equiv.Perm K` such that
    `(ρ d).rep y = u (d.rep x)` whenever `mk y = Ψbar (mk x)`. -/
def QuotientInducesPartitions {dirs dirs' : Finset (Direction K V)}
    (Ψbar : (V ⧸ radical dirs) ≃ (V ⧸ radical dirs'))
    (ρ : Direction K V → Direction K V) : Prop :=
  Ψbar 0 = 0 ∧
  Set.BijOn ρ (dirs : Set (Direction K V)) (dirs' : Set (Direction K V)) ∧
  ∀ d ∈ dirs, ∃ u : Equiv.Perm K, u 0 = 0 ∧
    ∀ x y : V, Submodule.Quotient.mk (p := radical dirs') y =
      Ψbar (Submodule.Quotient.mk (p := radical dirs) x) →
      (ρ d).rep y = u (d.rep x)

/-- Every zero-fixing fiber lift `Ψ` of a partition-inducing quotient bijection `Ψbar`
    automatically satisfies `PreservesHyperplanePartitions Ψ dirs dirs' ρ`. -/
lemma preservesHyperplanePartitions_of_quotient_lift {dirs dirs' : Finset (Direction K V)}
    {Ψbar : (V ⧸ radical dirs) ≃ (V ⧸ radical dirs')}
    {ρ : Direction K V → Direction K V}
    (hind : QuotientInducesPartitions Ψbar ρ)
    {Ψ : Equiv.Perm V} (hΨ0 : Ψ 0 = 0)
    (hquot : ∀ x : V, Submodule.Quotient.mk (p := radical dirs') (Ψ x) =
      Ψbar (Submodule.Quotient.mk x)) :
    PreservesHyperplanePartitions Ψ dirs dirs' ρ := by
  refine ⟨hΨ0, hind.2.1, fun d hd => ?_⟩
  obtain ⟨u, hu0, heval⟩ := hind.2.2 d hd
  exact ⟨u, hu0, fun x => heval x (Ψ x) (hquot x)⟩

/-- **Phase 1A.7 (Exact `BlockIso` Extension Count)**:
    When `Ψbar : (V ⧸ R₀) ≃ (V ⧸ R₀')` induces the hyperplane-partition correspondence `ρ`
    between `A.dirs` and `B.dirs`, the subtype `BlockIsoLift A B Ψbar` of zero-fixing fiber lifts
    `Ψ : Equiv.Perm V` whose restriction to `X` is an actual unordered `BlockIso A B` (i.e.,
    preserves `A.blocks` onto `B.blocks`) is in **exact bijection** with `CompatibleLift A B Ψbar ρ`,
    and therefore has exact cardinality `(|R₀| - 1)! * ∏_{x̄ ≠ 0} (|R₀| - m(x̄))!` whenever
    `RefillCompatible A B Ψbar ρ` holds (and is empty otherwise). -/
def BlockIsoLift (A B : Presentation K V)
    (Ψbar : (V ⧸ radical A.dirs) ≃ (V ⧸ radical B.dirs)) : Type _ :=
  { Ψ : Equiv.Perm V //
      Ψ 0 = 0 ∧
      (∀ x : V, Submodule.Quotient.mk (p := radical B.dirs) (Ψ x) =
        Ψbar (Submodule.Quotient.mk x)) ∧
      (∀ h0 : Ψ 0 = 0,
        A.blocks.image (Finset.map (restrictNonzero Ψ h0).toEmbedding) = B.blocks) }

instance blockIsoLift_finite (A B : Presentation K V)
    (Ψbar : (V ⧸ radical A.dirs) ≃ (V ⧸ radical B.dirs)) :
    Finite (BlockIsoLift A B Ψbar) :=
  Finite.of_injective Subtype.val Subtype.val_injective

/-- Exact bijection `BlockIsoLift A B Ψbar ≃ CompatibleLift A B Ψbar ρ` whenever `Ψbar`
    induces the hyperplane-partition correspondence `ρ`. -/
def blockIsoLiftEquivCompatibleLift (hAdm : Admissible K V)
    {A B : Presentation K V}
    {Ψbar : (V ⧸ radical A.dirs) ≃ (V ⧸ radical B.dirs)}
    {ρ : Direction K V → Direction K V}
    (hind : QuotientInducesPartitions Ψbar ρ) :
    BlockIsoLift A B Ψbar ≃ CompatibleLift A B Ψbar ρ where
  toFun := fun ⟨Ψ, h0, hquot, hblks⟩ =>
    ⟨Ψ, h0, hquot,
      (preserves_blocks_iff_refill_eq hAdm Ψ ρ
        (preservesHyperplanePartitions_of_quotient_lift hind h0 hquot)).mp (hblks h0)⟩
  invFun := fun ⟨Ψ, h0, hquot, href⟩ =>
    ⟨Ψ, h0, hquot, fun h0' =>
      (preserves_blocks_iff_refill_eq hAdm Ψ ρ
        (preservesHyperplanePartitions_of_quotient_lift hind h0' hquot)).mpr href⟩
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _⟩ => rfl

/-- Exact count of actual `BlockIso` lifts for a fixed partition-inducing quotient bijection
    `(Ψbar, ρ)` under `RefillCompatible`. -/
theorem card_blockIsoLift (hAdm : Admissible K V)
    {A B : Presentation K V}
    {Ψbar : (V ⧸ radical A.dirs) ≃ (V ⧸ radical B.dirs)}
    {ρ : Direction K V → Direction K V}
    (hind : QuotientInducesPartitions Ψbar ρ)
    (hcardR : Fintype.card (radical A.dirs) = Fintype.card (radical B.dirs))
    (hcomp : RefillCompatible A B Ψbar ρ)
    [Fintype (BlockIsoLift A B Ψbar)] :
    Fintype.card (BlockIsoLift A B Ψbar) =
      (Fintype.card (radical A.dirs) - 1).factorial *
        ∏ xbar ∈ (Finset.univ : Finset (V ⧸ radical A.dirs)).erase 0,
          (Fintype.card (radical A.dirs) - fiberRefillMult A xbar).factorial := by
  haveI : Fintype (CompatibleLift A B Ψbar ρ) := Fintype.ofFinite _
  rw [Fintype.card_congr (blockIsoLiftEquivCompatibleLift hAdm hind)]
  exact card_compatibleLift Ψbar hind.1 hcardR ρ hcomp

/-- Exact count of composite `Ψ ∘ C` `BlockIso` lifts for a fixed shifted cycle `C` and
    partition-inducing quotient bijection `(Ψbar, ρ)` on the transported source `C(A)`. -/
theorem card_compositeBlockIsoLift (hAdm : Admissible K V)
    {A B : Presentation K V}
    {rs : List (Nonzero V)} (hnd : rs.Nodup) (hne : rs ≠ [])
    (htype : SatisfiesHierarchyTyping A rs)
    {Ψbar : (V ⧸ radical A.dirs) ≃ (V ⧸ radical B.dirs)}
    {ρ : Direction K V → Direction K V}
    (hind : QuotientInducesPartitions Ψbar ρ)
    (hcardR : Fintype.card (radical A.dirs) = Fintype.card (radical B.dirs))
    (hcomp : RefillCompatible (A.transportByCycle hnd hne htype) B Ψbar ρ)
    [Fintype (BlockIsoLift (A.transportByCycle hnd hne htype) B Ψbar)] :
    Fintype.card (BlockIsoLift (A.transportByCycle hnd hne htype) B Ψbar) =
      (Fintype.card (radical A.dirs) - 1).factorial *
        ∏ xbar ∈ (Finset.univ : Finset (V ⧸ radical A.dirs)).erase 0,
          (Fintype.card (radical A.dirs) -
            fiberRefillMult (A.transportByCycle hnd hne htype) xbar).factorial :=
  card_blockIsoLift hAdm (A := A.transportByCycle hnd hne htype) (B := B) hind hcardR hcomp

end ReviewResolutionA_Theorem44

section ReviewResolutionB_Lemma41

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V] [DecidableEq V]

/-- The subspace `W_c = span { (B i).rep | comp(i) = c } ≤ Dual K V` spanned by a connected
    component `c` of `supportGraph B hli hspan`. -/
def compSpan {dirs : Finset (Direction K V)} {r : ℕ}
    (B : Fin r → Direction K V)
    (hli : LinearIndependent K (fun i => (B i).rep))
    (hspan : Submodule.span K (Set.range (fun i => (B i).rep)) = spanDirs dirs)
    (c : (supportGraph B hli hspan).ConnectedComponent) : Submodule K (Module.Dual K V) :=
  Submodule.span K (Set.range (fun i : {j : Fin r // (supportGraph B hli hspan).connectedComponentMk j = c} =>
    (B i.val).rep))

/-- A direction `d ∈ dirs` has `d.rep ∈ compSpan B hli hspan c` iff every nonzero `B`-coordinate
    of `d` lies in component `c`. -/
lemma rep_mem_compSpan_iff {dirs : Finset (Direction K V)} {r : ℕ}
    (B : Fin r → Direction K V)
    (hli : LinearIndependent K (fun i => (B i).rep))
    (hspan : Submodule.span K (Set.range (fun i => (B i).rep)) = spanDirs dirs)
    (c : (supportGraph B hli hspan).ConnectedComponent)
    {d : Direction K V} (hd : d ∈ dirs) :
    d.rep ∈ compSpan B hli hspan c ↔
      ∀ i : Fin r, retainedCoord B hli hspan d hd i ≠ 0 →
        (supportGraph B hli hspan).connectedComponentMk i = c := by
  constructor
  · intro hmem i hi_ne
    -- Express d.rep as a K-linear combination of {B j | comp j = c}
    rw [compSpan, Submodule.mem_span_range_iff_exists_fun] at hmem
    rcases hmem with ⟨coeff, hcoeff⟩
    -- Compare against rep_eq_sum_retainedCoord by linear independence of B
    let f : Fin r → K := fun j =>
      if hj : (supportGraph B hli hspan).connectedComponentMk j = c then coeff ⟨j, hj⟩ else 0
    have hf_sum : ∑ j : Fin r, f j • (B j).rep = d.rep := by
      rw [← hcoeff]
      have h1 : ∑ j : Fin r, f j • (B j).rep =
          ∑ j ∈ Finset.univ.filter (fun j : Fin r => (supportGraph B hli hspan).connectedComponentMk j = c),
            f j • (B j).rep := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro j _ hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [f, hj]
      rw [h1]
      symm
      refine Finset.sum_bij (fun (k : {j : Fin r // (supportGraph B hli hspan).connectedComponentMk j = c}) _ => k.val)
        ?_ ?_ ?_ ?_
      · intro k _; simp [k.property]
      · intro k₁ _ k₂ _ h; exact Subtype.ext h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩
      · intro k _; dsimp only [f]; rw [dif_pos k.property]
    have hdiff : ∑ j : Fin r, (retainedCoord B hli hspan d hd j - f j) • (B j).rep = 0 := by
      have hsub : ∑ j : Fin r, (retainedCoord B hli hspan d hd j - f j) • (B j).rep =
          (∑ j : Fin r, retainedCoord B hli hspan d hd j • (B j).rep) - ∑ j : Fin r, f j • (B j).rep := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ext x; simp [sub_mul]
      rw [hsub, ← rep_eq_sum_retainedCoord B hli hspan d hd, hf_sum, sub_self]
    have hzero := Fintype.linearIndependent_iff.mp hli _ hdiff i
    have hfi : retainedCoord B hli hspan d hd i = f i := sub_eq_zero.mp hzero
    refine Classical.byContradiction fun hnc => ?_
    apply hi_ne
    rw [hfi]
    exact dif_neg hnc
  · intro hsupp
    rw [rep_eq_sum_retainedCoord B hli hspan d hd]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : retainedCoord B hli hspan d hd i = 0
    · rw [hi, zero_smul]; exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨⟨i, hsupp i hi⟩, rfl⟩

/-- **Phase 1B.1 (Exact Bridge `AdaptedSystem.compField = AdaptedCoords.minimalField`)**:
    For any `AdaptedSystem S` and any connected component `c` of `supportGraph B hli hspan`,
    restricting the coordinates of all component directions `D_c = {d ∈ dirs | d.rep ∈ compSpan c}`
    to the component vertices `C = {i : Fin r | comp i = c}` yields a connected component
    coordinate array `a_c` and an induced `AdaptedTreeData T_c` whose `minimalField T_c` is
    **definitionally equal** to `S.compField c`. -/
theorem adaptedSystem_compField_eq_minimalField
    {dirs : Finset (Direction K V)} {r : ℕ}
    {B : Fin r → Direction K V} {hB : ∀ i, B i ∈ dirs}
    {hli : LinearIndependent K (fun i => (B i).rep)}
    {hspan : Submodule.span K (Set.range (fun i => (B i).rep)) = spanDirs dirs}
    (S : AdaptedSystem B hB hli hspan)
    (c : (supportGraph B hli hspan).ConnectedComponent) :
    let G := supportGraph B hli hspan
    let C := { i : Fin r // G.connectedComponentMk i = c }
    let ι := { d : Direction K V // ∃ hd : d ∈ dirs, ∀ i : Fin r,
      retainedCoord B hli hspan d hd i ≠ 0 → G.connectedComponentMk i = c }
    let a : ι → C → K := fun d i => retainedCoord B hli hspan d.val d.property.1 i.val
    ∃ (hconn : (compSupportGraph a).Connected) (T : AdaptedTreeData a hconn ⟨S.root c, S.root_mem c⟩),
      S.compField c = minimalField T := by
  let G := supportGraph B hli hspan
  let C := { i : Fin r // G.connectedComponentMk i = c }
  let ι := { d : Direction K V // ∃ hd : d ∈ dirs, ∀ i : Fin r,
    retainedCoord B hli hspan d hd i ≠ 0 → G.connectedComponentMk i = c }
  let a : ι → C → K := fun d i => retainedCoord B hli hspan d.val d.property.1 i.val
  -- Adjacency in compSupportGraph a matches adjacency in G restricted to C!
  have hadj_iff : ∀ u v : C, (compSupportGraph a).Adj u v ↔ G.Adj u.val v.val := by
    intro u v
    constructor
    · rintro ⟨hne, d, hu, hv⟩
      exact ⟨fun h => hne (Subtype.ext h), d.val, d.property.1, hu, hv⟩
    · rintro ⟨hne, d, hd, hu, hv⟩
      have hsupp : ∀ i : Fin r, retainedCoord B hli hspan d hd i ≠ 0 → G.connectedComponentMk i = c := by
        intro i hi
        have hconn_d := (support_nonempty_and_connected B hli hspan d hd).2 i u.val hi hu
        exact (SimpleGraph.ConnectedComponent.sound hconn_d).trans u.property
      exact ⟨fun h => hne (congrArg Subtype.val h), ⟨d, hd, hsupp⟩, hu, hv⟩
  -- Every walk in G between two vertices in C stays in C, hence lifts to compSupportGraph a
  have hwalk_lift : ∀ {x y : Fin r} (w : G.Walk x y)
      (hx : G.connectedComponentMk x = c) (hy : G.connectedComponentMk y = c),
      (compSupportGraph a).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y w
    induction w with
    | nil => intro hx hy; exact SimpleGraph.Reachable.refl _
    | @cons x z y hxz w' ih =>
      intro hx hy
      have hz : G.connectedComponentMk z = c :=
        (SimpleGraph.ConnectedComponent.sound hxz.symm.reachable).trans hx
      have h1 : (compSupportGraph a).Adj ⟨x, hx⟩ ⟨z, hz⟩ := (hadj_iff ⟨x, hx⟩ ⟨z, hz⟩).mpr hxz
      exact h1.reachable.trans (ih hz hy)
  haveI : Nonempty C := ⟨⟨S.root c, S.root_mem c⟩⟩
  have hconn : (compSupportGraph a).Connected := by
    refine ⟨fun u v => ?_⟩
    have hreach : G.Reachable u.val v.val :=
      SimpleGraph.ConnectedComponent.eq.mp (u.property.trans v.property.symm)
    obtain ⟨w⟩ := hreach
    exact hwalk_lift w u.property v.property
  -- Distances in compSupportGraph a equal distances in G!
  have hdist_eq : ∀ u v : C, (compSupportGraph a).dist u v = G.dist u.val v.val := by
    intro u v
    apply le_antisymm
    · have hreach : G.Reachable u.val v.val :=
        SimpleGraph.ConnectedComponent.eq.mp (u.property.trans v.property.symm)
      obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
      -- Lift w of the same length into compSupportGraph a
      have hlift_len : ∀ {x y : Fin r} (w0 : G.Walk x y)
          (hx : G.connectedComponentMk x = c) (hy : G.connectedComponentMk y = c),
          ∃ w1 : (compSupportGraph a).Walk ⟨x, hx⟩ ⟨y, hy⟩, w1.length = w0.length := by
        intro x y w0
        induction w0 with
        | nil => intro hx hy; exact ⟨.nil, rfl⟩
        | @cons x z y hxz w' ih =>
          intro hx hy
          have hz : G.connectedComponentMk z = c :=
            (SimpleGraph.ConnectedComponent.sound hxz.symm.reachable).trans hx
          obtain ⟨w1, hw1⟩ := ih hz hy
          exact ⟨.cons ((hadj_iff ⟨x, hx⟩ ⟨z, hz⟩).mpr hxz) w1, by simp [hw1]⟩
      obtain ⟨w1, hw1⟩ := hlift_len w u.property v.property
      calc (compSupportGraph a).dist u v ≤ w1.length := SimpleGraph.dist_le w1
        _ = w.length := hw1
        _ = G.dist u.val v.val := hw
    · obtain ⟨w1, hw1⟩ := (hconn u v).exists_walk_length_eq_dist
      have hproj_len : ∀ {u' v' : C} (w0 : (compSupportGraph a).Walk u' v'),
          ∃ w : G.Walk u'.val v'.val, w.length = w0.length := by
        intro u' v' w0
        induction w0 with
        | nil => exact ⟨.nil, rfl⟩
        | @cons u' z' v' huz w' ih =>
          obtain ⟨w, hw⟩ := ih
          exact ⟨.cons ((hadj_iff u' z').mp huz) w, by simp [hw]⟩
      obtain ⟨w, hw⟩ := hproj_len w1
      calc G.dist u.val v.val ≤ w.length := SimpleGraph.dist_le w
        _ = w1.length := hw
        _ = (compSupportGraph a).dist u v := hw1
  -- Build AdaptedTreeData T directly from S's root, parent, and witnesses on c!
  let i₀ : C := ⟨S.root c, S.root_mem c⟩
  let parentC : C → C := fun i => ⟨S.parent i.val, (S.parent_comp i.val).trans i.property⟩
  have hw_supp : ∀ (i : C) (hi : i ≠ i₀),
      ∃ hd : S.witness i.val ∈ dirs,
        ∀ j : Fin r, retainedCoord B hli hspan (S.witness i.val) hd j ≠ 0 →
          G.connectedComponentMk j = c := by
    intro i hi
    have hi_ne : i.val ≠ S.root (G.connectedComponentMk i.val) := by
      rw [i.property]; exact fun h => hi (Subtype.ext h)
    have hd : S.witness i.val ∈ dirs := S.witness_mem i.val hi_ne
    refine ⟨hd, fun j hj => ?_⟩
    have hconn_d := (support_nonempty_and_connected B hli hspan _ hd).2 j i.val hj (S.edge_ne_zero i.val hi_ne)
    exact (SimpleGraph.ConnectedComponent.sound hconn_d).trans i.property
  -- Pick a dummy witness for the root i₀ (note: B i₀.val ∈ dirs has support {i₀.val} ⊆ c)
  have hB0_supp : ∃ hd : B i₀.val ∈ dirs,
      ∀ j : Fin r, retainedCoord B hli hspan (B i₀.val) hd j ≠ 0 → G.connectedComponentMk j = c := by
    refine ⟨hB i₀.val, fun j hj => ?_⟩
    have hji : j = i₀.val := by
      by_contra hne
      have hrep := rep_eq_sum_retainedCoord B hli hspan (B i₀.val) (hB i₀.val)
      have hdiff : ∑ k : Fin r,
          (retainedCoord B hli hspan (B i₀.val) (hB i₀.val) k -
            (if k = i₀.val then (1 : K) else 0)) • (B k).rep = 0 := by
        have hsub : ∑ k : Fin r,
            (retainedCoord B hli hspan (B i₀.val) (hB i₀.val) k -
              (if k = i₀.val then (1 : K) else 0)) • (B k).rep =
            (∑ k : Fin r, retainedCoord B hli hspan (B i₀.val) (hB i₀.val) k • (B k).rep) -
              ∑ k : Fin r, (if k = i₀.val then (1 : K) else 0) • (B k).rep := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ => by ext x; simp [sub_mul]; split_ifs <;> simp
        have h1 : ∑ k : Fin r, (if k = i₀.val then (1 : K) else 0) • (B k).rep = (B i₀.val).rep := by
          rw [Finset.sum_eq_single i₀.val]
          · rw [if_pos rfl, one_smul]
          · intro k _ hk; rw [if_neg hk, zero_smul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsub, ← hrep, h1, sub_self]
      have h0 := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hdiff j)
      rw [if_neg hne] at h0
      exact hj h0
    rw [hji]; exact i₀.property
  let witnessC : C → ι := fun i =>
    if hi : i = i₀ then ⟨B i₀.val, hB0_supp⟩
    else ⟨S.witness i.val, hw_supp i hi⟩
  have hwp_ne : ∀ (i : C) (hi : i ≠ i₀),
      retainedCoord B hli hspan (S.witness i.val) (S.witness_mem i.val (by rw [i.property]; exact fun h => hi (Subtype.ext h))) (S.parent i.val) ≠ 0 := by
    intro i hi
    have hi_ne : i.val ≠ S.root (G.connectedComponentMk i.val) := by
      rw [i.property]; exact fun h => hi (Subtype.ext h)
    have heq := S.edge_eq i.val hi_ne
    have hne := S.edge_ne_zero i.val hi_ne
    intro h0
    have hL : (S.scale (S.parent i.val) : K)⁻¹ *
        retainedCoord B hli hspan (S.witness i.val) (S.witness_mem i.val hi_ne) (S.parent i.val) = 0 := by
      rw [h0, mul_zero]
    rw [heq] at hL
    exact mul_ne_zero (inv_ne_zero (Units.ne_zero _)) hne hL
  let T : AdaptedTreeData a hconn i₀ :=
    { parent := parentC
      witness := witnessC
      parent_adj := fun i hi => by
        rw [hadj_iff]
        have hi_ne : i.val ≠ S.root (G.connectedComponentMk i.val) := by
          rw [i.property]; exact fun h => hi (Subtype.ext h)
        have hpi_ne : S.parent i.val ≠ i.val := by
          intro h
          have hlt : G.dist (S.root (G.connectedComponentMk i.val)) (S.parent i.val) <
              G.dist (S.root (G.connectedComponentMk i.val)) i.val := S.parent_dist_lt i.val hi_ne
          rw [h] at hlt
          exact lt_irrefl _ hlt
        exact ⟨hpi_ne, S.witness i.val, S.witness_mem i.val hi_ne, hwp_ne i hi, S.edge_ne_zero i.val hi_ne⟩
      parent_dist_lt := fun i hi => by
        rw [hdist_eq, hdist_eq]
        have hi_ne : i.val ≠ S.root (G.connectedComponentMk i.val) := by
          rw [i.property]; exact fun h => hi (Subtype.ext h)
        have hlt : G.dist (S.root (G.connectedComponentMk i.val)) (S.parent i.val) <
            G.dist (S.root (G.connectedComponentMk i.val)) i.val := S.parent_dist_lt i.val hi_ne
        rw [i.property] at hlt
        exact hlt
      witness_parent_ne := fun i hi => by
        simp only [a, witnessC, dif_neg hi, parentC]
        exact hwp_ne i hi
      witness_self_ne := fun i hi => by
        have hi_ne : i.val ≠ S.root (G.connectedComponentMk i.val) := by
          rw [i.property]; exact fun h => hi (Subtype.ext h)
        simp only [a, witnessC, dif_neg hi]
        exact S.edge_ne_zero i.val hi_ne }
  -- Prove S.scale i.val = (S.scale i₀.val) * treeScale T i by induction on dist(i₀, i)!
  have hscale_rel : ∀ n : ℕ, ∀ i : C, (compSupportGraph a).dist i₀ i ≤ n →
      (S.scale i.val : K) = (S.scale i₀.val : K) * (treeScale T i : K) := by
    intro n
    induction n with
    | zero =>
      intro i hdist
      have hi0 : i = i₀ := by
        have h0 : (compSupportGraph a).dist i₀ i = 0 := Nat.le_zero.mp hdist
        exact ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
          (not_not.mpr (hconn i₀ i))).symm
      subst hi0
      rw [treeScale_root T]
      simp
    | succ m ih =>
      intro i hdist
      by_cases hi0 : i = i₀
      · subst hi0; rw [treeScale_root T]; simp
      · have hp_lt := T.parent_dist_lt i hi0
        have hp_ih := ih (T.parent i) (by omega)
        rw [treeScale_ne_root T hi0]
        have hi_ne : i.val ≠ S.root (G.connectedComponentMk i.val) := by
          rw [i.property]; exact fun h => hi0 (Subtype.ext h)
        have heq := S.edge_eq i.val hi_ne
        have hsc_p : (S.scale (S.parent i.val) : K) ≠ 0 := Units.ne_zero _
        have hsc_i : (S.scale i.val : K) ≠ 0 := Units.ne_zero _
        have hap : a (T.witness i) (T.parent i) ≠ 0 := T.witness_parent_ne i hi0
        have hai : a (T.witness i) i ≠ 0 := T.witness_self_ne i hi0
        -- Note T.parent i = ⟨S.parent i.val, _⟩ and a (T.witness i) _ = retainedCoord (S.witness i.val) _
        have heq' : (S.scale (S.parent i.val) : K)⁻¹ * a (T.witness i) (T.parent i) =
            (S.scale i.val : K)⁻¹ * a (T.witness i) i := by
          simpa [a, T, witnessC, dif_neg hi0, parentC] using heq
        have hstep : (S.scale i.val : K) =
            (S.scale (S.parent i.val) : K) * (a (T.witness i) i * (a (T.witness i) (T.parent i))⁻¹) := by
          have h1 : (S.scale i.val : K) * a (T.witness i) (T.parent i) =
              (S.scale (S.parent i.val) : K) * a (T.witness i) i := by
            calc (S.scale i.val : K) * a (T.witness i) (T.parent i)
                = (S.scale i.val : K) * (S.scale (S.parent i.val) : K) *
                    ((S.scale (S.parent i.val) : K)⁻¹ * a (T.witness i) (T.parent i)) := by
                  field_simp [hsc_p]; ring
              _ = (S.scale i.val : K) * (S.scale (S.parent i.val) : K) *
                    ((S.scale i.val : K)⁻¹ * a (T.witness i) i) := by rw [heq']
              _ = (S.scale (S.parent i.val) : K) * a (T.witness i) i := by
                  field_simp [hsc_i]; ring
          calc (S.scale i.val : K)
              = ((S.scale i.val : K) * a (T.witness i) (T.parent i)) * (a (T.witness i) (T.parent i))⁻¹ := by
                field_simp [hap]
            _ = ((S.scale (S.parent i.val) : K) * a (T.witness i) i) * (a (T.witness i) (T.parent i))⁻¹ := by
                rw [h1]
            _ = (S.scale (S.parent i.val) : K) * (a (T.witness i) i * (a (T.witness i) (T.parent i))⁻¹) := by
                ring
        rw [hstep]
        have hp_ih' : (S.scale (S.parent i.val) : K) =
            (S.scale i₀.val : K) * (treeScale T (T.parent i) : K) := hp_ih
        rw [hp_ih']
        ring
  -- Therefore S.coord d hd i.val = (S.scale i₀.val)⁻¹ * adaptedCoord T ⟨d, ...⟩ i, so ALL ratios match!
  refine ⟨hconn, T, ?_⟩
  have hcoord_rel : ∀ (d : ι) (i : C),
      S.coord d.val d.property.1 i.val = (S.scale i₀.val : K)⁻¹ * adaptedCoord T d i := by
    intro d i
    unfold AdaptedSystem.coord adaptedCoord
    have hsc := hscale_rel ((compSupportGraph a).dist i₀ i) i le_rfl
    rw [hsc, mul_inv, mul_assoc]
  apply le_antisymm
  · rw [AdaptedSystem.compField, Subfield.closure_le]
    rintro t ⟨d, hd, i, j, hi_c, hj_c, hai_ne, haj_ne, rfl⟩
    have hsupp : ∀ k : Fin r, retainedCoord B hli hspan d hd k ≠ 0 → G.connectedComponentMk k = c := by
      intro k hk
      have hai0 : retainedCoord B hli hspan d hd i ≠ 0 := fun h0 =>
        hai_ne (by simp [AdaptedSystem.coord, h0])
      exact (SimpleGraph.ConnectedComponent.sound
        ((support_nonempty_and_connected B hli hspan d hd).2 k i hk hai0)).trans hi_c
    let d' : ι := ⟨d, hd, hsupp⟩
    let i' : C := ⟨i, hi_c⟩
    let j' : C := ⟨j, hj_c⟩
    have hratio : S.coord d hd j / S.coord d hd i = adaptedCoord T d' j' / adaptedCoord T d' i' := by
      rw [hcoord_rel d' j', hcoord_rel d' i', mul_div_mul_left _ _ (inv_ne_zero (Units.ne_zero _))]
    rw [hratio]
    apply Subfield.subset_closure
    refine ⟨d', i', j', ?_, ?_, rfl⟩
    · intro h0; exact hai_ne (by rw [hcoord_rel d' i', h0, mul_zero])
    · intro h0; exact haj_ne (by rw [hcoord_rel d' j', h0, mul_zero])
  · rw [minimalField, Subfield.closure_le]
    rintro t ⟨d', i', j', hi_ne, hj_ne, rfl⟩
    have hratio : adaptedCoord T d' j' / adaptedCoord T d' i' =
        S.coord d'.val d'.property.1 j'.val / S.coord d'.val d'.property.1 i'.val := by
      rw [hcoord_rel d' j', hcoord_rel d' i', mul_div_mul_left _ _ (inv_ne_zero (Units.ne_zero _))]
    rw [hratio]
    apply Subfield.subset_closure
    refine ⟨d'.val, d'.property.1, i'.val, j'.val, i'.property, j'.property, ?_, ?_, rfl⟩
    · rw [hcoord_rel d' i']; exact mul_ne_zero (inv_ne_zero (Units.ne_zero _)) hi_ne
    · rw [hcoord_rel d' j']; exact mul_ne_zero (inv_ne_zero (Units.ne_zero _)) hj_ne

/-- **Phase 1B.2 (Full Lemma 4.1 Independence of Retained Basis, Spanning Tree, Root, and Witnesses)**:
    Let `B₁` and `B₂` be **any two retained bases** of `spanDirs dirs`, equipped with **any two**
    `AdaptedSystem`s `S₁` and `S₂` (arbitrary roots, spanning trees, and edge witnesses).
    For any connected components `c₁` of `supportGraph B₁` and `c₂` of `supportGraph B₂` spanning
    the same matroid component subspace (`compSpan B₁ c₁ = compSpan B₂ c₂`), their minimal fields
    of definition are **identical**: `S₁.compField c₁ = S₂.compField c₂`. -/
theorem adaptedSystem_compField_indep_of_basis
    {dirs : Finset (Direction K V)} {r₁ r₂ : ℕ}
    {B₁ : Fin r₁ → Direction K V} {hB₁ : ∀ i, B₁ i ∈ dirs}
    {hli₁ : LinearIndependent K (fun i => (B₁ i).rep)}
    {hspan₁ : Submodule.span K (Set.range (fun i => (B₁ i).rep)) = spanDirs dirs}
    (S₁ : AdaptedSystem B₁ hB₁ hli₁ hspan₁)
    {B₂ : Fin r₂ → Direction K V} {hB₂ : ∀ j, B₂ j ∈ dirs}
    {hli₂ : LinearIndependent K (fun j => (B₂ j).rep)}
    {hspan₂ : Submodule.span K (Set.range (fun j => (B₂ j).rep)) = spanDirs dirs}
    (S₂ : AdaptedSystem B₂ hB₂ hli₂ hspan₂)
    (c₁ : (supportGraph B₁ hli₁ hspan₁).ConnectedComponent)
    (c₂ : (supportGraph B₂ hli₂ hspan₂).ConnectedComponent)
    (hW : compSpan B₁ hli₁ hspan₁ c₁ = compSpan B₂ hli₂ hspan₂ c₂) :
    S₁.compField c₁ = S₂.compField c₂ := by
  -- Prove one direction `S₁.compField c₁ ≤ S₂.compField c₂` via general GL realizability, then apply symmetrically
  suffices hle : ∀ {rA rB : ℕ}
      {BA : Fin rA → Direction K V} {hBA : ∀ i, BA i ∈ dirs}
      {hliA : LinearIndependent K (fun i => (BA i).rep)}
      {hspanA : Submodule.span K (Set.range (fun i => (BA i).rep)) = spanDirs dirs}
      (SA : AdaptedSystem BA hBA hliA hspanA)
      {BB : Fin rB → Direction K V} {hBB : ∀ j, BB j ∈ dirs}
      {hliB : LinearIndependent K (fun j => (BB j).rep)}
      {hspanB : Submodule.span K (Set.range (fun j => (BB j).rep)) = spanDirs dirs}
      (SB : AdaptedSystem BB hBB hliB hspanB)
      (cA : (supportGraph BA hliA hspanA).ConnectedComponent)
      (cB : (supportGraph BB hliB hspanB).ConnectedComponent),
      compSpan BA hliA hspanA cA = compSpan BB hliB hspanB cB →
      SA.compField cA ≤ SB.compField cB by
    exact le_antisymm (hle S₁ S₂ c₁ c₂ hW) (hle S₂ S₁ c₂ c₁ hW.symm)
  intro rA rB BA hBA hliA hspanA SA BB hBB hliB hspanB SB cA cB hWAB
  -- Bridge SA.compField cA to minimalField TA and SB.compField cB to minimalField TB
  obtain ⟨hconnA, TA, hfieldA⟩ := adaptedSystem_compField_eq_minimalField SA cA
  obtain ⟨hconnB, TB, hfieldB⟩ := adaptedSystem_compField_eq_minimalField SB cB
  rw [hfieldA, hfieldB]
  let GA := supportGraph BA hliA hspanA
  let GB := supportGraph BB hliB hspanB
  let CA := { i : Fin rA // GA.connectedComponentMk i = cA }
  let CB := { j : Fin rB // GB.connectedComponentMk j = cB }
  haveI : Fintype CA := Subtype.fintype _
  haveI : Fintype CB := Subtype.fintype _
  -- Construct K-linear basis equivalences (CA → K) ≃ₗ[K] W and (CB → K) ≃ₗ[K] W where W = compSpan BA cA
  let W := compSpan BA hliA hspanA cA
  have hliCA : LinearIndependent K (fun i : CA => (⟨(BA i.val).rep,
      Submodule.subset_span ⟨i, rfl⟩⟩ : W)) :=
    LinearIndependent.of_comp W.subtype (hliA.comp Subtype.val Subtype.val_injective)
  have hspanCA : ⊤ ≤ Submodule.span K (Set.range (fun i : CA => (⟨(BA i.val).rep,
      Submodule.subset_span ⟨i, rfl⟩⟩ : W))) := by
    intro ⟨w, hw⟩ _
    rw [Submodule.mem_span_range_iff_exists_fun]
    have hw' : w ∈ compSpan BA hliA hspanA cA := hw
    rw [compSpan, Submodule.mem_span_range_iff_exists_fun] at hw'
    rcases hw' with ⟨c, hc⟩
    refine ⟨c, Subtype.ext ?_⟩
    simpa [Submodule.coe_sum, SetLike.val_smul] using hc
  let bA : Basis CA K W := Basis.mk hliCA hspanCA
  -- Similarly build basis bB of W indexed by CB using rescaled basis vectors (treeScale TB j) • (BB j).rep!
  have hB_in_W : ∀ j : CB, (BB j.val).rep ∈ W := fun j => by
    change (BB j.val).rep ∈ compSpan BA hliA hspanA cA
    rw [hWAB]; exact Submodule.subset_span ⟨j, rfl⟩
  have hliCB : LinearIndependent K (fun j : CB => (⟨(treeScale TB j : K) • (BB j.val).rep,
      Submodule.smul_mem W _ (hB_in_W j)⟩ : W)) :=
    LinearIndependent.of_comp W.subtype
      ((hliB.comp Subtype.val Subtype.val_injective).units_smul (fun j => treeScale TB j))
  have hspanCB : ⊤ ≤ Submodule.span K (Set.range (fun j : CB =>
      (⟨(treeScale TB j : K) • (BB j.val).rep, Submodule.smul_mem W _ (hB_in_W j)⟩ : W))) := by
    intro ⟨w, hw⟩ _
    rw [Submodule.mem_span_range_iff_exists_fun]
    have hw' : w ∈ compSpan BB hliB hspanB cB := hWAB ▸ hw
    rw [compSpan, Submodule.mem_span_range_iff_exists_fun] at hw'
    rcases hw' with ⟨c, hc⟩
    refine ⟨fun j => c j * (treeScale TB j : K)⁻¹, Subtype.ext ?_⟩
    simp only [Submodule.coe_sum, SetLike.val_smul]
    rw [← hc]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), mul_one]
  let bB : Basis CB K W := Basis.mk hliCB hspanCB
  -- Since both bA and bB are K-bases of W, |CA| = finrank W = |CB|, giving a bijection e : CA ≃ CB
  have hcardC : Fintype.card CA = Fintype.card CB := by
    rw [← Module.finrank_eq_card_basis bA, ← Module.finrank_eq_card_basis bB]
  let e : CA ≃ CB := Fintype.equivOfCardEq hcardC
  -- Build the K-linear change-of-basis map M : (CA → K) ≃ₗ[K] (CA → K) sending
  -- coordinate vector v in basis bA to its adapted coordinates in basis bB (reindexed by e)!
  let M : (CA → K) ≃ₗ[K] (CA → K) :=
    (bA.equivFun.symm.trans bB.equivFun).trans (LinearEquiv.funCongrLeft K K e)
  -- Key property: for ANY d ∈ dirs with d.rep ∈ W, if v_d(i) = retainedCoord BA d i (i ∈ CA),
  -- then M v_d k = adaptedCoord TB d (e k)!
  have hM_coord : ∀ (d : Direction K V) (hd : d ∈ dirs)
      (hsuppA : ∀ i : Fin rA, retainedCoord BA hliA hspanA d hd i ≠ 0 → GA.connectedComponentMk i = cA)
      (hsuppB : ∀ j : Fin rB, retainedCoord BB hliB hspanB d hd j ≠ 0 → GB.connectedComponentMk j = cB)
      (k : CA),
      M (fun i : CA => retainedCoord BA hliA hspanA d hd i.val) k =
        adaptedCoord TB ⟨d, hd, hsuppB⟩ (e k) := by
    intro d hd hsuppA hsuppB k
    -- First show bA.equivFun.symm (fun i => retainedCoord BA d i) = ⟨d.rep, _⟩
    have hdW : d.rep ∈ W := (rep_mem_compSpan_iff BA hliA hspanA cA hd).mpr hsuppA
    have hA_eq : bA.equivFun.symm (fun i : CA => retainedCoord BA hliA hspanA d hd i.val) = ⟨d.rep, hdW⟩ := by
      apply Subtype.ext
      rw [Basis.equivFun_symm_apply, Submodule.coe_sum]
      change _ = d.rep
      rw [rep_eq_sum_retainedCoord BA hliA hspanA d hd]
      symm
      have h1 : ∑ i : Fin rA, retainedCoord BA hliA hspanA d hd i • (BA i).rep =
          ∑ i ∈ Finset.univ.filter (fun i : Fin rA => GA.connectedComponentMk i = cA),
            retainedCoord BA hliA hspanA d hd i • (BA i).rep := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i _ hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have h0 : retainedCoord BA hliA hspanA d hd i = 0 :=
          Classical.byContradiction fun hne => hi (hsuppA i hne)
        rw [h0, zero_smul]
      rw [h1]
      refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
      · intro i _; exact ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩, rfl⟩
      · intro i _; simp [bA, Basis.mk_apply]
    -- Second show bB.equivFun ⟨d.rep, hdW⟩ j = adaptedCoord TB ⟨d, hd, hsuppB⟩ j
    have hB_eq : bB.equivFun ⟨d.rep, hdW⟩ = fun j : CB => adaptedCoord TB ⟨d, hd, hsuppB⟩ j := by
      apply bB.equivFun.symm.injective
      rw [LinearEquiv.symm_apply_apply]
      apply Subtype.ext
      rw [Basis.equivFun_symm_apply, Submodule.coe_sum]
      change d.rep = _
      rw [rep_eq_sum_retainedCoord BB hliB hspanB d hd]
      have h1 : ∑ j : Fin rB, retainedCoord BB hliB hspanB d hd j • (BB j).rep =
          ∑ j ∈ Finset.univ.filter (fun j : Fin rB => GB.connectedComponentMk j = cB),
            retainedCoord BB hliB hspanB d hd j • (BB j).rep := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro j _ hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have h0 : retainedCoord BB hliB hspanB d hd j = 0 :=
          Classical.byContradiction fun hne => hj (hsuppB j hne)
        rw [h0, zero_smul]
      rw [h1]
      symm
      refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩
      · intro j₁ _ j₂ _ h; exact Subtype.ext h
      · intro j hj; exact ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩
      · intro j _
        simp only [bB, Basis.mk_apply, SetLike.val_smul, adaptedCoord, smul_smul]
        rw [mul_comm ((treeScale TB j : K)⁻¹), mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), mul_one]
    change bB.equivFun (bA.equivFun.symm (fun i : CA => retainedCoord BA hliA hspanA d hd i.val)) (e k) = _
    rw [hA_eq, hB_eq]
  -- Now apply general GL linear realizability minimality `minimalField_le_of_linear_realizable`!
  -- Every direction d ∈ D_c (including every basis direction BA i for i ∈ CA!) has a scalar s_d ∈ Kˣ
  -- placing M (s_d • a_A d) inside (minimalField TB)^CA!
  have hreal_dir : ∀ (d : Direction K V) (hd : d ∈ dirs)
      (hsuppA : ∀ i : Fin rA, retainedCoord BA hliA hspanA d hd i ≠ 0 → GA.connectedComponentMk i = cA),
      ∃ s : Kˣ, ∀ k : CA,
        M ((s : K) • (fun i : CA => retainedCoord BA hliA hspanA d hd i.val)) k ∈ minimalField TB := by
    intro d hd hsuppA
    have hdW : d.rep ∈ W := (rep_mem_compSpan_iff BA hliA hspanA cA hd).mpr hsuppA
    have hsuppB : ∀ j : Fin rB, retainedCoord BB hliB hspanB d hd j ≠ 0 → GB.connectedComponentMk j = cB :=
      (rep_mem_compSpan_iff BB hliB hspanB cB hd).mp (hWAB ▸ hdW)
    obtain ⟨j₀, hj₀⟩ := (support_nonempty_and_connected BB hliB hspanB d hd).1
    let j₀C : CB := ⟨j₀, hsuppB j₀ hj₀⟩
    have ha_ne : adaptedCoord TB ⟨d, hd, hsuppB⟩ j₀C ≠ 0 :=
      mul_ne_zero (inv_ne_zero (Units.ne_zero _)) hj₀
    refine ⟨Units.mk0 (adaptedCoord TB ⟨d, hd, hsuppB⟩ j₀C)⁻¹ (inv_ne_zero ha_ne), fun k => ?_⟩
    rw [map_smul, Pi.smul_apply, smul_eq_mul, hM_coord d hd hsuppA hsuppB k, Units.val_mk0]
    simpa [div_eq_inv_mul] using adaptedCoord_realized_over_minimalField TB ⟨d, hd, hsuppB⟩ ha_ne (e k)
  -- In particular, for each basis element i ∈ CA, retainedCoord BA (BA i) = Pi.single i 1!
  have hbasis_coord : ∀ (j : CA),
      (fun i : CA => retainedCoord BA hliA hspanA (BA j.val) (hBA j.val) i.val) =
        (Pi.single j (1 : K) : CA → K) := by
    intro j
    ext i
    have hrep := rep_eq_sum_retainedCoord BA hliA hspanA (BA j.val) (hBA j.val)
    have hdiff : ∑ k : Fin rA,
        (retainedCoord BA hliA hspanA (BA j.val) (hBA j.val) k -
          (if k = j.val then (1 : K) else 0)) • (BA k).rep = 0 := by
      have hsub : ∑ k : Fin rA,
          (retainedCoord BA hliA hspanA (BA j.val) (hBA j.val) k -
            (if k = j.val then (1 : K) else 0)) • (BA k).rep =
          (∑ k : Fin rA, retainedCoord BA hliA hspanA (BA j.val) (hBA j.val) k • (BA k).rep) -
            ∑ k : Fin rA, (if k = j.val then (1 : K) else 0) • (BA k).rep := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ext x; simp [sub_mul]; split_ifs <;> simp
      have h1 : ∑ k : Fin rA, (if k = j.val then (1 : K) else 0) • (BA k).rep = (BA j.val).rep := by
        rw [Finset.sum_eq_single j.val]
        · rw [if_pos rfl, one_smul]
        · intro k _ hk; rw [if_neg hk, zero_smul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsub, ← hrep, h1, sub_self]
    have h0 := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hliA _ hdiff i.val)
    rw [h0]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      rw [if_neg hne, Pi.single_eq_of_ne hij]
  have hbasis_supp : ∀ j : CA,
      ∀ i : Fin rA, retainedCoord BA hliA hspanA (BA j.val) (hBA j.val) i ≠ 0 →
        GA.connectedComponentMk i = cA := by
    intro j i hi
    have hrep := rep_eq_sum_retainedCoord BA hliA hspanA (BA j.val) (hBA j.val)
    have hdiff : ∑ k : Fin rA,
        (retainedCoord BA hliA hspanA (BA j.val) (hBA j.val) k -
          (if k = j.val then (1 : K) else 0)) • (BA k).rep = 0 := by
      have hsub : ∑ k : Fin rA,
          (retainedCoord BA hliA hspanA (BA j.val) (hBA j.val) k -
            (if k = j.val then (1 : K) else 0)) • (BA k).rep =
          (∑ k : Fin rA, retainedCoord BA hliA hspanA (BA j.val) (hBA j.val) k • (BA k).rep) -
            ∑ k : Fin rA, (if k = j.val then (1 : K) else 0) • (BA k).rep := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ext x; simp [sub_mul]; split_ifs <;> simp
      have h1 : ∑ k : Fin rA, (if k = j.val then (1 : K) else 0) • (BA k).rep = (BA j.val).rep := by
        rw [Finset.sum_eq_single j.val]
        · rw [if_pos rfl, one_smul]
        · intro k _ hk; rw [if_neg hk, zero_smul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsub, ← hrep, h1, sub_self]
    have h0 := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hliA _ hdiff i)
    by_cases hij : i = j.val
    · rw [hij]; exact j.property
    · exfalso; apply hi; rw [h0, if_neg hij]
  let μ : CA → Kˣ := fun j => Classical.choose (hreal_dir (BA j.val) (hBA j.val) (hbasis_supp j))
  have hbasisE : ∀ j k : CA, M ((μ j : K) • (Pi.single j (1 : K) : CA → K)) k ∈ minimalField TB := by
    intro j k
    rw [← hbasis_coord j]
    exact Classical.choose_spec (hreal_dir (BA j.val) (hBA j.val) (hbasis_supp j)) k
  exact minimalField_le_of_linear_realizable TA (minimalField TB) M μ hbasisE
    (fun d => hreal_dir d.val d.property.1 d.property.2)

end ReviewResolutionB_Lemma41

end AffineRigidity
