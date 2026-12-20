import AffineRigidity.HyperplaneCard

set_option linter.unusedSectionVars false

/-!
# Lemma 3.1 — Intrinsic Class Recovery (`Affine_Rigidity_v2_1.pdf`)

Formalizes Lemma 3.1 in the full admissible regime `(q ≥ 3 ∧ d ≥ 3) ∨ (q = 2 ∧ d ≥ 4)`:
* Distinctness of all `q * n` blocks of any presentation `A`.
* Uniform endpoint-pair characterization: `(B₁ ∩ B₂).card = 1` iff `{B₁, B₂} = {P_d, H_{d, d(t_d)}}`
  for a unique `d ∈ A.dirs`, holding simultaneously in both `q ≥ 3, d ≥ 3` and `q = 2, d ≥ 4`.
* Disjointness characterization of centers (and `K_q - e` class recovery for `q ≥ 3`).
* For any abstract unordered block-family isomorphism `Φ : BlockIso A B`:
  - Induced direction bijection `ρ = Φ.dirMap hAdm : A.dirs → B.dirs`.
  - Refill equivariance `Φ(t_d) = t'_{ρ(d)}`.
  - Preservation of unordered endpoint pairs and centers.
  - Exact flipped/unflipped dichotomy.
-/

namespace AffineRigidity

open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V] [DecidableEq V]

/-- Within a single direction, `intactBlock d` is injective in `a : Kˣ`. -/
lemma intactBlock_injective (d : Direction K V) : Function.Injective (intactBlock d) := by
  intro a b hab
  by_contra hne
  have hdisj := disjoint_intactBlock_of_ne d hne
  have h0 : (intactBlock d a).card = 0 := by
    have h := Finset.disjoint_iff_inter_eq_empty.mp hdisj
    rw [hab, Finset.inter_self] at h
    rw [hab, h, Finset.card_empty]
  rw [card_intactBlock] at h0
  have hpos : 0 < (Fintype.card K) ^ (Module.finrank K V - 1) :=
    pow_pos Fintype.card_pos _
  omega

namespace Presentation

section PresentationStructure

variable (A : Presentation K V)

/-- Every block in `A.classBlocks d` (`d ∈ A.dirs`) has cardinality `q^(d - 1)`. -/
lemma card_of_mem_classBlocks {d : Direction K V} (hd : d ∈ A.dirs)
    {blk : Finset (Nonzero V)} (hblk : blk ∈ A.classBlocks d) :
    blk.card = (Fintype.card K) ^ (Module.finrank K V - 1) := by
  simp only [Presentation.classBlocks, Finset.mem_insert, Finset.mem_image,
    Finset.mem_univ, true_and] at hblk
  rcases hblk with rfl | ⟨a, rfl⟩
  · exact card_paddedBlock d (A.refill_admissible d hd)
  · exact card_intactBlock d a

/-- Every block in `A.blocks` has cardinality `q^(d - 1)`. -/
lemma card_of_mem_blocks {blk : Finset (Nonzero V)} (hblk : blk ∈ A.blocks) :
    blk.card = (Fintype.card K) ^ (Module.finrank K V - 1) := by
  rcases Finset.mem_biUnion.mp hblk with ⟨d, hd, hbd⟩
  exact A.card_of_mem_classBlocks hd hbd

/-- Intersection cardinality bounds `m - 1 ≤ |B₁ ∩ B₂| ≤ m + 1` for blocks in distinct directions. -/
lemma card_inter_bounds_of_ne_dir {d₁ d₂ : Direction K V} (hd₁ : d₁ ∈ A.dirs) (hd₂ : d₂ ∈ A.dirs)
    (hne : d₁ ≠ d₂) {B₁ B₂ : Finset (Nonzero V)}
    (hB₁ : B₁ ∈ A.classBlocks d₁) (hB₂ : B₂ ∈ A.classBlocks d₂) :
    mParam K V - 1 ≤ (B₁ ∩ B₂).card ∧ (B₁ ∩ B₂).card ≤ mParam K V + 1 := by
  simp only [Presentation.classBlocks, Finset.mem_insert, Finset.mem_image,
    Finset.mem_univ, true_and] at hB₁ hB₂
  rcases hB₁ with rfl | ⟨a, rfl⟩ <;> rcases hB₂ with rfl | ⟨b, rfl⟩
  · exact card_paddedBlock_inter_paddedBlock_bounds hne
      (A.refill_admissible d₁ hd₁) (A.refill_admissible d₂ hd₂)
  · rw [Presentation.padded, card_paddedBlock_inter_intactBlock hne (A.refill_admissible d₁ hd₁) b]
    split_ifs <;> omega
  · rw [Finset.inter_comm, Presentation.padded,
      card_paddedBlock_inter_intactBlock hne.symm (A.refill_admissible d₂ hd₂) a]
    split_ifs <;> omega
  · rw [card_intactBlock_inter_intactBlock hne a b]
    omega

/-- Blocks from distinct directions are never equal in the admissible regime. -/
lemma ne_of_mem_classBlocks_of_ne_dir (hAdm : Admissible K V)
    {d₁ d₂ : Direction K V} (hd₁ : d₁ ∈ A.dirs) (hd₂ : d₂ ∈ A.dirs) (hne : d₁ ≠ d₂)
    {B₁ B₂ : Finset (Nonzero V)} (hB₁ : B₁ ∈ A.classBlocks d₁) (hB₂ : B₂ ∈ A.classBlocks d₂) :
    B₁ ≠ B₂ := by
  intro heq
  subst heq
  have hcard : B₁.card = (Fintype.card K) ^ (Module.finrank K V - 1) :=
    A.card_of_mem_classBlocks hd₁ hB₁
  have hle : (B₁ ∩ B₁).card ≤ mParam K V + 1 :=
    (A.card_inter_bounds_of_ne_dir hd₁ hd₂ hne hB₁ hB₂).2
  rw [Finset.inter_self, hcard] at hle
  have hlt := mParam_add_one_lt_blockCard hAdm
  omega

/-- Blocks from distinct directions are never disjoint in the admissible regime. -/
lemma not_disjoint_of_ne_dir (hAdm : Admissible K V)
    {d₁ d₂ : Direction K V} (hd₁ : d₁ ∈ A.dirs) (hd₂ : d₂ ∈ A.dirs) (hne : d₁ ≠ d₂)
    {B₁ B₂ : Finset (Nonzero V)} (hB₁ : B₁ ∈ A.classBlocks d₁) (hB₂ : B₂ ∈ A.classBlocks d₂) :
    ¬ Disjoint B₁ B₂ := by
  intro hdisj
  have h0 : (B₁ ∩ B₂).card = 0 := by
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty]
  have hge := (A.card_inter_bounds_of_ne_dir hd₁ hd₂ hne hB₁ hB₂).1
  have hm := two_le_mParam_sub_one hAdm
  omega

/-- Within a single direction, `P_d` is never equal to any intact block `H_{d, a}`. -/
lemma padded_ne_intactBlock (hAdm : Admissible K V)
    {d : Direction K V} (hd : d ∈ A.dirs) (a : Kˣ) :
    A.padded d ≠ intactBlock d a := by
  intro heq
  have hcard : (A.padded d).card = (Fintype.card K) ^ (Module.finrank K V - 1) :=
    card_paddedBlock d (A.refill_admissible d hd)
  have hlt := mParam_add_one_lt_blockCard hAdm
  have hm := three_le_mParam hAdm
  by_cases ha : d.rep (A.refill d).val = (a : K)
  · have hinter := paddedBlock_inter_intactBlock_eq_singleton d ha
    have h1 : (A.padded d ∩ intactBlock d a).card = 1 := by
      rw [Presentation.padded, hinter, Finset.card_singleton]
    rw [heq, Finset.inter_self, card_intactBlock] at h1
    omega
  · have hdisj := disjoint_paddedBlock_intactBlock d ha
    have h0 : (A.padded d ∩ intactBlock d a).card = 0 := by
      rw [Presentation.padded, Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty]
    rw [heq, Finset.inter_self, card_intactBlock] at h0
    omega

/-- Each parallel class `A.classBlocks d` has exact cardinality `q = |K|`. -/
lemma card_classBlocks (hAdm : Admissible K V) {d : Direction K V} (hd : d ∈ A.dirs) :
    (A.classBlocks d).card = Fintype.card K := by
  unfold Presentation.classBlocks
  have hnotmem : A.padded d ∉ (Finset.univ : Finset Kˣ).image (fun a => intactBlock d a) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro a ha
    exact A.padded_ne_intactBlock hAdm hd a ha.symm
  rw [Finset.card_insert_of_not_mem hnotmem,
    Finset.card_image_of_injective _ (intactBlock_injective d),
    Finset.card_univ, Fintype.card_units]
  have hq : 2 ≤ Fintype.card K := admissible_two_le_card hAdm
  omega

/-- **Lemma 3.1 (Part 1)**: All `q * n` blocks of `A` are pairwise distinct. -/
theorem card_blocks (hAdm : Admissible K V) :
    A.blocks.card = Fintype.card K * A.dirs.card := by
  unfold Presentation.blocks
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (fun d hd => A.card_classBlocks hAdm hd), Finset.sum_const,
      smul_eq_mul, mul_comm]
  · intro d₁ hd₁ d₂ hd₂ hne
    change Disjoint (A.classBlocks d₁) (A.classBlocks d₂)
    rw [Finset.disjoint_left]
    intro blk h1 h2
    exact A.ne_of_mem_classBlocks_of_ne_dir hAdm hd₁ hd₂ hne h1 h2 rfl

/-- Unique direction ownership of any block in `A.blocks`. -/
lemma eq_dir_of_mem_classBlocks (hAdm : Admissible K V)
    {d₁ d₂ : Direction K V} (hd₁ : d₁ ∈ A.dirs) (hd₂ : d₂ ∈ A.dirs)
    {B : Finset (Nonzero V)} (h1 : B ∈ A.classBlocks d₁) (h2 : B ∈ A.classBlocks d₂) :
    d₁ = d₂ := by
  by_contra hne
  exact A.ne_of_mem_classBlocks_of_ne_dir hAdm hd₁ hd₂ hne h1 h2 rfl

/-- `P_d ∩ H_{d, d(t_d)} = {t_d}` has cardinality 1. -/
lemma padded_inter_endpointIntact {d : Direction K V} (hd : d ∈ A.dirs) :
    A.padded d ∩ A.endpointIntact d hd = {A.refill d} :=
  paddedBlock_inter_intactBlock_eq_singleton d rfl

/-- **Lemma 3.1 (Uniform Endpoint-Pair Recovery)**: In the full admissible regime
    (`q ≥ 3, d ≥ 3` OR `q = 2, d ≥ 4`), two blocks `B₁, B₂ ∈ A.blocks` satisfy
    `|B₁ ∩ B₂| = 1` if and only if `{B₁, B₂} = {P_d, H_{d, d(t_d)}}` for some `d ∈ A.dirs`. -/
theorem card_inter_eq_one_iff (hAdm : Admissible K V)
    {B₁ B₂ : Finset (Nonzero V)} (hB₁ : B₁ ∈ A.blocks) (hB₂ : B₂ ∈ A.blocks) :
    (B₁ ∩ B₂).card = 1 ↔
      ∃ (d : Direction K V) (hd : d ∈ A.dirs),
        (B₁ = A.padded d ∧ B₂ = A.endpointIntact d hd) ∨
        (B₁ = A.endpointIntact d hd ∧ B₂ = A.padded d) := by
  constructor
  · intro hcard
    rcases Finset.mem_biUnion.mp hB₁ with ⟨d₁, hd₁, h1⟩
    rcases Finset.mem_biUnion.mp hB₂ with ⟨d₂, hd₂, h2⟩
    have hd_eq : d₁ = d₂ := by
      by_contra hne
      have hge := (A.card_inter_bounds_of_ne_dir hd₁ hd₂ hne h1 h2).1
      have hm := two_le_mParam_sub_one hAdm
      omega
    subst hd_eq
    refine ⟨d₁, hd₁, ?_⟩
    simp only [Presentation.classBlocks, Finset.mem_insert, Finset.mem_image,
      Finset.mem_univ, true_and] at h1 h2
    rcases h1 with rfl | ⟨a, rfl⟩ <;> rcases h2 with rfl | ⟨b, rfl⟩
    · exfalso
      rw [Finset.inter_self, Presentation.padded, card_paddedBlock d₁ (A.refill_admissible d₁ hd₁)] at hcard
      have hlt := mParam_add_one_lt_blockCard hAdm
      have hm := three_le_mParam hAdm
      omega
    · left
      refine ⟨rfl, ?_⟩
      by_cases hb : d₁.rep (A.refill d₁).val = (b : K)
      · unfold Presentation.endpointIntact Presentation.refillUnit
        congr 1
        exact Units.ext hb.symm
      · exfalso
        have hdisj := disjoint_paddedBlock_intactBlock d₁ hb
        rw [Presentation.padded, Finset.disjoint_iff_inter_eq_empty.mp hdisj,
          Finset.card_empty] at hcard
        omega
    · right
      refine ⟨?_, rfl⟩
      by_cases ha : d₁.rep (A.refill d₁).val = (a : K)
      · unfold Presentation.endpointIntact Presentation.refillUnit
        congr 1
        exact Units.ext ha.symm
      · exfalso
        have hdisj := disjoint_paddedBlock_intactBlock d₁ ha
        rw [Finset.inter_comm, Presentation.padded, Finset.disjoint_iff_inter_eq_empty.mp hdisj,
          Finset.card_empty] at hcard
        omega
    · exfalso
      by_cases hab : a = b
      · subst hab
        rw [Finset.inter_self, card_intactBlock] at hcard
        have hlt := mParam_add_one_lt_blockCard hAdm
        have hm := three_le_mParam hAdm
        omega
      · have hdisj := disjoint_intactBlock_of_ne d₁ hab
        rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty] at hcard
        omega
  · rintro ⟨d, hd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [A.padded_inter_endpointIntact hd, Finset.card_singleton]
    · rw [Finset.inter_comm, A.padded_inter_endpointIntact hd, Finset.card_singleton]

/-- **Lemma 3.1 (Center Characterization)**: A block `B ∈ A.blocks` is disjoint from `P_d`
    if and only if `B` is a center of direction `d` (`H_{d, a}` with `a ≠ d(t_d)`). -/
theorem disjoint_padded_iff_isCenter (hAdm : Admissible K V)
    {d : Direction K V} (hd : d ∈ A.dirs) {B : Finset (Nonzero V)} (hB : B ∈ A.blocks) :
    Disjoint B (A.padded d) ↔ ∃ a : Kˣ, A.isCenterUnit d hd a ∧ B = intactBlock d a := by
  constructor
  · intro hdisj
    rcases Finset.mem_biUnion.mp hB with ⟨d', hd', hBd'⟩
    have hdeq : d' = d := by
      by_contra hne
      exact A.not_disjoint_of_ne_dir hAdm hd' hd hne hBd' (A.mem_classBlocks_padded d) hdisj
    subst d'
    simp only [Presentation.classBlocks, Finset.mem_insert, Finset.mem_image,
      Finset.mem_univ, true_and] at hBd'
    rcases hBd' with rfl | ⟨a, rfl⟩
    · exfalso
      have h0 : (A.padded d).card = 0 := by
        have h := Finset.disjoint_iff_inter_eq_empty.mp hdisj
        rw [Finset.inter_self] at h
        rw [h, Finset.card_empty]
      rw [Presentation.padded, card_paddedBlock d (A.refill_admissible d hd)] at h0
      have hpos : 0 < (Fintype.card K) ^ (Module.finrank K V - 1) := pow_pos Fintype.card_pos _
      omega
    · refine ⟨a, ?_, rfl⟩
      intro ha
      have h1 : (intactBlock d a ∩ A.padded d).card = 1 := by
        rw [Finset.inter_comm, ha]
        change (A.padded d ∩ A.endpointIntact d hd).card = 1
        rw [A.padded_inter_endpointIntact hd, Finset.card_singleton]
      rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty] at h1
      omega
  · rintro ⟨a, ha, rfl⟩
    apply Disjoint.symm
    apply disjoint_paddedBlock_intactBlock
    intro heq
    exact ha (Units.ext heq.symm)

/-- Equivalently, a block `B ∈ A.blocks` is disjoint from `H_{d, d(t_d)}` iff `B` is a center of `d`. -/
theorem disjoint_endpointIntact_iff_isCenter (hAdm : Admissible K V)
    {d : Direction K V} (hd : d ∈ A.dirs) {B : Finset (Nonzero V)} (hB : B ∈ A.blocks) :
    Disjoint B (A.endpointIntact d hd) ↔ ∃ a : Kˣ, A.isCenterUnit d hd a ∧ B = intactBlock d a := by
  constructor
  · intro hdisj
    rcases Finset.mem_biUnion.mp hB with ⟨d', hd', hBd'⟩
    have hdeq : d' = d := by
      by_contra hne
      exact A.not_disjoint_of_ne_dir hAdm hd' hd hne hBd'
        (A.mem_classBlocks_intact d (A.refillUnit d hd)) hdisj
    subst d'
    simp only [Presentation.classBlocks, Finset.mem_insert, Finset.mem_image,
      Finset.mem_univ, true_and] at hBd'
    rcases hBd' with rfl | ⟨a, rfl⟩
    · exfalso
      have h1 : (A.padded d ∩ A.endpointIntact d hd).card = 1 := by
        rw [A.padded_inter_endpointIntact hd, Finset.card_singleton]
      rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty] at h1
      omega
    · refine ⟨a, ?_, rfl⟩
      intro ha
      subst ha
      have h0 : (A.endpointIntact d hd).card = 0 := by
        have h := Finset.disjoint_iff_inter_eq_empty.mp hdisj
        change A.endpointIntact d hd ∩ A.endpointIntact d hd = ∅ at h
        rw [Finset.inter_self] at h
        rw [h, Finset.card_empty]
      rw [Presentation.endpointIntact, card_intactBlock] at h0
      have hpos : 0 < (Fintype.card K) ^ (Module.finrank K V - 1) := pow_pos Fintype.card_pos _
      omega
  · rintro ⟨a, ha, rfl⟩
    exact disjoint_intactBlock_of_ne d ha

end PresentationStructure

end Presentation

section IsoRecovery

variable {A B : Presentation K V}

/-- Every `d ∈ A.dirs` determines a unique target direction `d' ∈ B.dirs` matching its endpoint pair. -/
lemma BlockIso.exists_target_dir (Φ : BlockIso A B) (hAdm : Admissible K V)
    {d : Direction K V} (hd : d ∈ A.dirs) :
    ∃ (d' : Direction K V) (hd' : d' ∈ B.dirs),
      (Φ.mapBlock (A.padded d) = B.padded d' ∧
        Φ.mapBlock (A.endpointIntact d hd) = B.endpointIntact d' hd') ∨
      (Φ.mapBlock (A.padded d) = B.endpointIntact d' hd' ∧
        Φ.mapBlock (A.endpointIntact d hd) = B.padded d') := by
  have h1 : (Φ.mapBlock (A.padded d) ∩ Φ.mapBlock (A.endpointIntact d hd)).card = 1 := by
    rw [Φ.card_mapBlock_inter, A.padded_inter_endpointIntact hd, Finset.card_singleton]
  exact (B.card_inter_eq_one_iff hAdm
    (Φ.mapBlock_mem (A.mem_blocks_padded hd))
    (Φ.mapBlock_mem (A.mem_blocks_endpointIntact hd))).mp h1

/-- The induced direction map `ρ : D_A → D_B` from Lemma 3.1. -/
noncomputable def BlockIso.dirMap (Φ : BlockIso A B) (hAdm : Admissible K V)
    (d : Direction K V) : Direction K V :=
  if hd : d ∈ A.dirs then Classical.choose (Φ.exists_target_dir hAdm hd) else d

lemma BlockIso.dirMap_mem (Φ : BlockIso A B) (hAdm : Admissible K V)
    {d : Direction K V} (hd : d ∈ A.dirs) :
    Φ.dirMap hAdm d ∈ B.dirs := by
  unfold BlockIso.dirMap
  rw [dif_pos hd]
  exact Classical.choose (Classical.choose_spec (Φ.exists_target_dir hAdm hd))

/-- **Lemma 3.1 (Endpoint-Pair Preservation)**: `Φ` maps `{P_d, H_{d, d(t_d)}}` onto
    `{P'_{ρ(d)}, H'_{ρ(d), ρ(d)(t'_{ρ(d)})}}`. -/
theorem BlockIso.dirMap_endpoints (Φ : BlockIso A B) (hAdm : Admissible K V)
    {d : Direction K V} (hd : d ∈ A.dirs) :
    (Φ.mapBlock (A.padded d) = B.padded (Φ.dirMap hAdm d) ∧
      Φ.mapBlock (A.endpointIntact d hd) = B.endpointIntact (Φ.dirMap hAdm d) (Φ.dirMap_mem hAdm hd)) ∨
    (Φ.mapBlock (A.padded d) = B.endpointIntact (Φ.dirMap hAdm d) (Φ.dirMap_mem hAdm hd) ∧
      Φ.mapBlock (A.endpointIntact d hd) = B.padded (Φ.dirMap hAdm d)) := by
  have hspec := Classical.choose_spec (Classical.choose_spec (Φ.exists_target_dir hAdm hd))
  unfold BlockIso.dirMap
  simpa [dif_pos hd] using hspec

/-- **Lemma 3.1 (Refill Equivariance)**: `Φ(t_d) = t'_{ρ(d)}` for all `d ∈ A.dirs`. -/
theorem BlockIso.dirMap_refill (Φ : BlockIso A B) (hAdm : Admissible K V)
    {d : Direction K V} (hd : d ∈ A.dirs) :
    Φ.toEquiv (A.refill d) = B.refill (Φ.dirMap hAdm d) := by
  have h1 : Φ.mapBlock (A.padded d ∩ A.endpointIntact d hd) = {Φ.toEquiv (A.refill d)} := by
    rw [A.padded_inter_endpointIntact hd]
    ext y
    simp [BlockIso.mapBlock]
  rw [Φ.mapBlock_inter] at h1
  have h2 : Φ.mapBlock (A.padded d) ∩ Φ.mapBlock (A.endpointIntact d hd) =
      {B.refill (Φ.dirMap hAdm d)} := by
    rcases Φ.dirMap_endpoints hAdm hd with ⟨hp, he⟩ | ⟨hp, he⟩
    · rw [hp, he, B.padded_inter_endpointIntact (Φ.dirMap_mem hAdm hd)]
    · rw [hp, he, Finset.inter_comm, B.padded_inter_endpointIntact (Φ.dirMap_mem hAdm hd)]
  rw [h2] at h1
  exact Finset.singleton_injective h1.symm

/-- `ρ = Φ.dirMap hAdm` is injective on `A.dirs`. -/
theorem BlockIso.dirMap_injOn (Φ : BlockIso A B) (hAdm : Admissible K V) :
    Set.InjOn (Φ.dirMap hAdm) (A.dirs : Set (Direction K V)) := by
  intro d₁ hd₁ d₂ hd₂ heq
  have hd₁' : d₁ ∈ A.dirs := hd₁
  have hd₂' : d₂ ∈ A.dirs := hd₂
  have h1 := Φ.dirMap_endpoints hAdm hd₁'
  have h2 := Φ.dirMap_endpoints hAdm hd₂'
  have hend_eq : B.endpointIntact (Φ.dirMap hAdm d₁) (Φ.dirMap_mem hAdm hd₁') =
      B.endpointIntact (Φ.dirMap hAdm d₂) (Φ.dirMap_mem hAdm hd₂') := by
    simp only [Presentation.endpointIntact, Presentation.refillUnit, heq]
  have hpad_eq : B.padded (Φ.dirMap hAdm d₁) = B.padded (Φ.dirMap hAdm d₂) := by
    rw [heq]
  have hmem : A.padded d₁ ∈ A.classBlocks d₂ := by
    rcases h1 with ⟨hp1, _⟩ | ⟨hp1, _⟩ <;> rcases h2 with ⟨hp2, he2⟩ | ⟨hp2, he2⟩
    · have : A.padded d₁ = A.padded d₂ := Φ.mapBlock_injective (hp1.trans (hpad_eq.trans hp2.symm))
      rw [this]; exact A.mem_classBlocks_padded d₂
    · have : A.padded d₁ = A.endpointIntact d₂ hd₂' := Φ.mapBlock_injective (hp1.trans (hpad_eq.trans he2.symm))
      rw [this]; exact A.mem_classBlocks_intact d₂ _
    · have : A.padded d₁ = A.endpointIntact d₂ hd₂' := Φ.mapBlock_injective (hp1.trans (hend_eq.trans he2.symm))
      rw [this]; exact A.mem_classBlocks_intact d₂ _
    · have : A.padded d₁ = A.padded d₂ := Φ.mapBlock_injective (hp1.trans (hend_eq.trans hp2.symm))
      rw [this]; exact A.mem_classBlocks_padded d₂
  exact A.eq_dir_of_mem_classBlocks hAdm hd₁' hd₂' (A.mem_classBlocks_padded d₁) hmem

/-- `ρ = Φ.dirMap hAdm` is surjective onto `B.dirs`. -/
theorem BlockIso.dirMap_surjOn (Φ : BlockIso A B) (hAdm : Admissible K V) :
    Set.SurjOn (Φ.dirMap hAdm) (A.dirs : Set (Direction K V)) (B.dirs : Set (Direction K V)) := by
  intro d' hd'
  have hd'm : d' ∈ B.dirs := hd'
  have h1 : (Φ.symm.mapBlock (B.padded d') ∩ Φ.symm.mapBlock (B.endpointIntact d' hd'm)).card = 1 := by
    rw [Φ.symm.card_mapBlock_inter, B.padded_inter_endpointIntact hd'm, Finset.card_singleton]
  rcases (A.card_inter_eq_one_iff hAdm
    (Φ.symm.mapBlock_mem (B.mem_blocks_padded hd'm))
    (Φ.symm.mapBlock_mem (B.mem_blocks_endpointIntact hd'm))).mp h1 with ⟨d, hd, hcase⟩
  refine ⟨d, hd, ?_⟩
  have hmap_symm : ∀ blk : Finset (Nonzero V), Φ.mapBlock (Φ.symm.mapBlock blk) = blk := by
    intro blk; ext y; simp [BlockIso.mapBlock, BlockIso.symm]
  have hp_mem : Φ.mapBlock (A.padded d) ∈ B.classBlocks d' := by
    rcases hcase with ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [← h1, hmap_symm]; exact B.mem_classBlocks_padded d'
    · rw [← h2, hmap_symm]; exact B.mem_classBlocks_intact d' _
  have hp_mem2 : Φ.mapBlock (A.padded d) ∈ B.classBlocks (Φ.dirMap hAdm d) := by
    rcases Φ.dirMap_endpoints hAdm hd with ⟨hp, _⟩ | ⟨hp, _⟩
    · rw [hp]; exact B.mem_classBlocks_padded _
    · rw [hp]; exact B.mem_classBlocks_intact _ _
  exact B.eq_dir_of_mem_classBlocks hAdm (Φ.dirMap_mem hAdm hd) hd'm hp_mem2 hp_mem

/-- **Lemma 3.1 (Direction Count Equality)**: `|D_A| = |D_B|`. -/
theorem BlockIso.card_dirs_eq (Φ : BlockIso A B) (hAdm : Admissible K V) :
    A.dirs.card = B.dirs.card := by
  refine Finset.card_bij (fun d _ => Φ.dirMap hAdm d) ?_ ?_ ?_
  · intro d hd; exact Φ.dirMap_mem hAdm hd
  · intro d₁ hd₁ d₂ hd₂ h; exact Φ.dirMap_injOn hAdm hd₁ hd₂ h
  · intro d' hd'
    rcases Φ.dirMap_surjOn hAdm hd' with ⟨d, hd, hdd'⟩
    exact ⟨d, hd, hdd'⟩

/-- **Lemma 3.1 (Center Preservation)**: Every center of `d ∈ A.dirs` maps to a center of `ρ(d)`. -/
theorem BlockIso.mapBlock_center (Φ : BlockIso A B) (hAdm : Admissible K V)
    {d : Direction K V} (hd : d ∈ A.dirs) {a : Kˣ} (ha : A.isCenterUnit d hd a) :
    ∃ b : Kˣ, B.isCenterUnit (Φ.dirMap hAdm d) (Φ.dirMap_mem hAdm hd) b ∧
      Φ.mapBlock (intactBlock d a) = intactBlock (Φ.dirMap hAdm d) b := by
  have hdisj_p : Disjoint (intactBlock d a) (A.padded d) :=
    (A.disjoint_padded_iff_isCenter hAdm hd (A.mem_blocks_intact hd a)).mpr ⟨a, ha, rfl⟩
  have hdisj_e : Disjoint (intactBlock d a) (A.endpointIntact d hd) :=
    (A.disjoint_endpointIntact_iff_isCenter hAdm hd (A.mem_blocks_intact hd a)).mpr ⟨a, ha, rfl⟩
  have hmap_mem : Φ.mapBlock (intactBlock d a) ∈ B.blocks :=
    Φ.mapBlock_mem (A.mem_blocks_intact hd a)
  rcases Φ.dirMap_endpoints hAdm hd with ⟨hp, _⟩ | ⟨_, he⟩
  · have hdisj' : Disjoint (Φ.mapBlock (intactBlock d a)) (B.padded (Φ.dirMap hAdm d)) := by
      rw [← hp, Φ.mapBlock_disjoint_iff]
      exact hdisj_p
    exact (B.disjoint_padded_iff_isCenter hAdm (Φ.dirMap_mem hAdm hd) hmap_mem).mp hdisj'
  · have hdisj' : Disjoint (Φ.mapBlock (intactBlock d a)) (B.padded (Φ.dirMap hAdm d)) := by
      rw [← he, Φ.mapBlock_disjoint_iff]
      exact hdisj_e
    exact (B.disjoint_padded_iff_isCenter hAdm (Φ.dirMap_mem hAdm hd) hmap_mem).mp hdisj'

/-- Exact characterization of `isFlipped` in terms of `dirMap`. -/
theorem BlockIso.isFlipped_iff (Φ : BlockIso A B) (hAdm : Admissible K V)
    {d : Direction K V} (hd : d ∈ A.dirs) :
    Φ.isFlipped d ↔
      Φ.mapBlock (A.padded d) = B.endpointIntact (Φ.dirMap hAdm d) (Φ.dirMap_mem hAdm hd) := by
  constructor
  · rintro ⟨d', hd', a, heq⟩
    rcases Φ.dirMap_endpoints hAdm hd with ⟨hp, _⟩ | ⟨hp, _⟩
    · exfalso
      have hdeq : d' = Φ.dirMap hAdm d :=
        B.eq_dir_of_mem_classBlocks hAdm hd' (Φ.dirMap_mem hAdm hd)
          (heq ▸ B.mem_classBlocks_intact d' a) (hp ▸ B.mem_classBlocks_padded _)
      subst hdeq
      exact B.padded_ne_intactBlock hAdm hd' a (hp.symm.trans heq)
    · exact hp
  · intro hp
    exact ⟨Φ.dirMap hAdm d, Φ.dirMap_mem hAdm hd, B.refillUnit _ (Φ.dirMap_mem hAdm hd), hp⟩

/-- Exact characterization of `isUnflipped` in terms of `dirMap`. -/
theorem BlockIso.isUnflipped_iff (Φ : BlockIso A B) (hAdm : Admissible K V)
    {d : Direction K V} (hd : d ∈ A.dirs) :
    Φ.isUnflipped d ↔ Φ.mapBlock (A.padded d) = B.padded (Φ.dirMap hAdm d) := by
  constructor
  · rintro ⟨d', hd', heq⟩
    rcases Φ.dirMap_endpoints hAdm hd with ⟨hp, _⟩ | ⟨hp, _⟩
    · exact hp
    · exfalso
      have hdeq : d' = Φ.dirMap hAdm d :=
        B.eq_dir_of_mem_classBlocks hAdm hd' (Φ.dirMap_mem hAdm hd)
          (heq ▸ B.mem_classBlocks_padded d') (hp ▸ B.mem_classBlocks_intact _ _)
      subst hdeq
      exact B.padded_ne_intactBlock hAdm hd' _ (heq.symm.trans hp)
  · intro hp
    exact ⟨Φ.dirMap hAdm d, Φ.dirMap_mem hAdm hd, hp⟩

/-- Every retained direction is either flipped or unflipped (exclusively). -/
theorem BlockIso.not_isFlipped_iff_isUnflipped (Φ : BlockIso A B) (hAdm : Admissible K V)
    {d : Direction K V} (hd : d ∈ A.dirs) :
    ¬ Φ.isFlipped d ↔ Φ.isUnflipped d := by
  rw [Φ.isFlipped_iff hAdm hd, Φ.isUnflipped_iff hAdm hd]
  rcases Φ.dirMap_endpoints hAdm hd with ⟨hp, _⟩ | ⟨hp, _⟩
  · constructor
    · intro _; exact hp
    · intro _ hcontra
      exact B.padded_ne_intactBlock hAdm (Φ.dirMap_mem hAdm hd) _ (hp.symm.trans hcontra)
  · constructor
    · intro hnf; exact absurd hp hnf
    · intro hunf
      exact absurd (hunf.symm.trans hp) (B.padded_ne_intactBlock hAdm (Φ.dirMap_mem hAdm hd) _)

/-- If `d` is unflipped, its intact endpoint maps to the target intact endpoint. -/
lemma BlockIso.mapBlock_endpointIntact_of_not_isFlipped (Φ : BlockIso A B) (hAdm : Admissible K V)
    {d : Direction K V} (hd : d ∈ A.dirs) (hnf : ¬ Φ.isFlipped d) :
    Φ.mapBlock (A.endpointIntact d hd) =
      B.endpointIntact (Φ.dirMap hAdm d) (Φ.dirMap_mem hAdm hd) := by
  rcases Φ.dirMap_endpoints hAdm hd with ⟨_, he⟩ | ⟨hp, _⟩
  · exact he
  · exact absurd ((Φ.isFlipped_iff hAdm hd).mpr hp) hnf

/-- If `d` is flipped, its intact endpoint maps to the target padded block. -/
lemma BlockIso.mapBlock_endpointIntact_of_isFlipped (Φ : BlockIso A B) (hAdm : Admissible K V)
    {d : Direction K V} (hd : d ∈ A.dirs) (hf : Φ.isFlipped d) :
    Φ.mapBlock (A.endpointIntact d hd) = B.padded (Φ.dirMap hAdm d) := by
  rcases Φ.dirMap_endpoints hAdm hd with ⟨hp, _⟩ | ⟨_, he⟩
  · exfalso
    have hfl := (Φ.isFlipped_iff hAdm hd).mp hf
    exact B.padded_ne_intactBlock hAdm (Φ.dirMap_mem hAdm hd) _ (hp.symm.trans hfl)
  · exact he

end IsoRecovery

end AffineRigidity
