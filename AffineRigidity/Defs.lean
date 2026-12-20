import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.GroupTheory.Perm.List

/-!
# Foundational Definitions for Generalized Affine Rigidity

Formalizes Section 2 of *Nested Supports, Shifted Cycles, and Sharp Rigidity of
Punctured and Refilled Affine Hyperplane Families* (`Affine_Rigidity_v2_1.pdf`).

## Main definitions
* `AffineRigidity.Nonzero V`: nonzero points `X = V \ {0}`.
* `AffineRigidity.Direction K V`: projective directions `ℙ(V*)`.
* `AffineRigidity.Admissible K V`: `(q ≥ 3 ∧ d ≥ 3) ∨ (q = 2 ∧ d ≥ 4)`.
* `AffineRigidity.intactBlock`, `AffineRigidity.paddedBlock`: intact nonzero affine hyperplanes
  and punctured-and-refilled zero hyperplanes.
* `AffineRigidity.Presentation K V`: retained direction set `D ⊆ ℙ(V*)` (nonempty) with
  admissible refills `t_f ∈ X \ ker f`.
* `AffineRigidity.BlockIso A B`: abstract unordered block-family isomorphism `Φ : X ≃ X`
  carrying `F(A)` onto `F(B)` with no presupposition of direction, class, or refill preservation.
* `AffineRigidity.isFlipped`, `AffineRigidity.isUnflipped`, `AffineRigidity.flippedDirs`,
  `AffineRigidity.detectionSupport`.
* `AffineRigidity.cyclePerm`, `AffineRigidity.shiftedCycleV`, `AffineRigidity.shiftedCycle`,
  `AffineRigidity.exceptionalSwap`.
* `AffineRigidity.SemilinearEquivV`: `ΓL(d, q)` represented as semilinear automorphisms of `V`.
-/

namespace AffineRigidity

open scoped Classical

section BasicTypes

variable (K : Type*) [Field K]
variable (V : Type*) [AddCommGroup V] [Module K V]

/-- Nonzero points `X = V \ {0}`. -/
abbrev Nonzero (V : Type*) [Zero V] := {x : V // x ≠ 0}

/-- Projective directions `ℙ(V*)`, nonzero linear functionals modulo nonzero scalar equivalence. -/
abbrev Direction := Projectivization K (Module.Dual K V)

/-- Cardinality of the ground field `q = |K|`. -/
noncomputable def fieldCard (K : Type*) [Fintype K] : ℕ := Fintype.card K

/-- Dimension `d = dim_K V`. -/
noncomputable def spaceDim : ℕ := Module.finrank K V

/-- Intersection parameter `m = q^(d - 2)`. -/
noncomputable def mParam (K V : Type*) [Field K] [Fintype K] [AddCommGroup V] [Module K V] : ℕ :=
  (Fintype.card K) ^ (Module.finrank K V - 2)

/-- Projective count `N_j(q) = (q^j - 1) / (q - 1)`, with `N_0(q) = 0`. -/
def Nproj (q j : ℕ) : ℕ := (q ^ j - 1) / (q - 1)

/-- Hierarchy density bound `n_k(d, q) = k * q^(d - k) + N_{d-k}(q)`, with `n_0(d, q) = N_d(q)`. -/
def nBound (d q k : ℕ) : ℕ := k * q ^ (d - k) + Nproj q (d - k)

/-- The admissible parameter regime: `(q ≥ 3 ∧ d ≥ 3) ∨ (q = 2 ∧ d ≥ 4)`. -/
def Admissible (K V : Type*) [Field K] [Fintype K] [AddCommGroup V] [Module K V] : Prop :=
  (3 ≤ Fintype.card K ∧ 3 ≤ Module.finrank K V) ∨
  (Fintype.card K = 2 ∧ 4 ≤ Module.finrank K V)

/-- A semilinear automorphism of `V` over `K` (element of `ΓL(d, q)`):
    an additive equivalence with a field automorphism `σ ∈ Aut(K)` such that
    `L(c • x) = σ(c) • L(x)`. -/
structure SemilinearAuto (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  aut : K ≃+* K
  toEquiv : V ≃+ V
  map_smul' : ∀ (c : K) (x : V), toEquiv (c • x) = aut c • toEquiv x

end BasicTypes

section DirectionProps

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The kernel `ker f ⊆ V` of a projective direction `[f] ∈ ℙ(V*)`. -/
noncomputable def Direction.ker (d : Direction K V) : Submodule K V :=
  LinearMap.ker d.rep

/-- Any nonzero representative `f` of `d` is a nonzero scalar multiple of `d.rep`. -/
lemma Direction.exists_unit_smul_rep {d : Direction K V} {f : Module.Dual K V} (hf : f ≠ 0)
    (hmk : Projectivization.mk K f hf = d) :
    ∃ c : Kˣ, c • d.rep = f := by
  have h : Projectivization.mk K d.rep d.rep_nonzero = Projectivization.mk K f hf := by
    rw [Projectivization.mk_rep, hmk]
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff K d.rep f d.rep_nonzero hf).mp h
  exact ⟨a⁻¹, by rw [← ha, inv_smul_smul]⟩

/-- Representative invariance of vanishing `f(x) = 0 ↔ d.rep(x) = 0`. -/
lemma Direction.apply_eq_zero_iff {d : Direction K V} {f : Module.Dual K V} (hf : f ≠ 0)
    (hmk : Projectivization.mk K f hf = d) (x : V) :
    f x = 0 ↔ d.rep x = 0 := by
  obtain ⟨c, rfl⟩ := Direction.exists_unit_smul_rep hf hmk
  simp [Units.smul_def, smul_eq_mul, Units.ne_zero]

/-- Representative invariance of kernel `ker f = d.ker`. -/
lemma Direction.ker_eq {d : Direction K V} {f : Module.Dual K V} (hf : f ≠ 0)
    (hmk : Projectivization.mk K f hf = d) :
    LinearMap.ker f = d.ker := by
  ext x
  exact Direction.apply_eq_zero_iff hf hmk x

/-- Representative invariance of equality of evaluations `f(x) = f(y) ↔ d.rep(x) = d.rep(y)`. -/
lemma Direction.apply_eq_iff {d : Direction K V} {f : Module.Dual K V} (hf : f ≠ 0)
    (hmk : Projectivization.mk K f hf = d) (x y : V) :
    f x = f y ↔ d.rep x = d.rep y := by
  obtain ⟨c, rfl⟩ := Direction.exists_unit_smul_rep hf hmk
  simp [Units.smul_def, smul_eq_mul, Units.ne_zero]

/-- Two directions are distinct iff their representatives are not nonzero scalar multiples. -/
lemma Direction.ne_iff_not_exists_smul {d₁ d₂ : Direction K V} :
    d₁ ≠ d₂ ↔ ¬ ∃ c : Kˣ, c • d₁.rep = d₂.rep := by
  conv_lhs => rw [← Projectivization.mk_rep d₁, ← Projectivization.mk_rep d₂]
  simp only [ne_eq, Projectivization.mk_eq_mk_iff]
  constructor
  · rintro h ⟨c, hc⟩
    exact h ⟨c⁻¹, by rw [← hc, inv_smul_smul]⟩
  · rintro h ⟨a, ha⟩
    exact h ⟨a⁻¹, by rw [← ha, inv_smul_smul]⟩

/-- Two directions are distinct iff their representatives are linearly independent over `K`. -/
lemma Direction.ne_iff_linearIndependent {d₁ d₂ : Direction K V} :
    d₁ ≠ d₂ ↔ LinearIndependent K ![d₁.rep, d₂.rep] := by
  rw [Direction.ne_iff_not_exists_smul, linearIndependent_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  constructor
  · intro h
    refine ⟨d₂.rep_nonzero, fun a ha => h ?_⟩
    by_cases ha0 : a = 0
    · exfalso
      rw [ha0, zero_smul] at ha
      exact d₁.rep_nonzero ha.symm
    · exact ⟨Units.mk0 a⁻¹ (inv_ne_zero ha0), by
        rw [Units.smul_def, Units.val_mk0, ← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]⟩
  · rintro ⟨_, h⟩ ⟨c, hc⟩
    exact h (c : K)⁻¹ (by rw [← hc, Units.smul_def, smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul])

end DirectionProps

section BlocksAndPresentations

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {V : Type*} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]

/-- Affine hyperplane level set `{x ∈ V | d.rep x = a}` in `V`. -/
noncomputable def levelV (d : Direction K V) (a : K) : Finset V :=
  Finset.univ.filter (fun x => d.rep x = a)

/-- Intact nonzero affine hyperplane `H_{d, a} = {x ∈ X | d.rep x = a}` for `a ∈ Kˣ`. -/
noncomputable def intactBlock (d : Direction K V) (a : Kˣ) : Finset (Nonzero V) :=
  Finset.univ.filter (fun x : Nonzero V => d.rep x.val = (a : K))

/-- Punctured zero hyperplane `ker d \ {0}` as a `Finset (Nonzero V)`. -/
noncomputable def puncturedKer (d : Direction K V) : Finset (Nonzero V) :=
  Finset.univ.filter (fun x : Nonzero V => d.rep x.val = 0)

/-- Padded (refilled) block `P_{d, t} = (ker d \ {0}) ∪ {t}` on `X = Nonzero V`. -/
noncomputable def paddedBlock (d : Direction K V) (t : Nonzero V) : Finset (Nonzero V) :=
  insert t (puncturedKer d)

/-- Representative invariance of the set of nonzero intact blocks of a direction `d`. -/
lemma intactBlocks_rep_invariant {d : Direction K V} {f : Module.Dual K V} (hf : f ≠ 0)
    (hmk : Projectivization.mk K f hf = d) :
    (Finset.univ : Finset Kˣ).image (fun (a : Kˣ) => Finset.univ.filter (fun x : Nonzero V => f x.val = (a : K))) =
    (Finset.univ : Finset Kˣ).image (fun (a : Kˣ) => intactBlock d a) := by
  obtain ⟨c, rfl⟩ := Direction.exists_unit_smul_rep hf hmk
  ext B
  simp only [Finset.mem_image, Finset.mem_univ, true_and, intactBlock]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨c⁻¹ * a, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.smul_apply,
      Units.smul_def, smul_eq_mul, Units.val_mul]
    constructor
    · intro h
      rw [h, Units.val_inv_eq_inv_val, ← mul_assoc, mul_inv_cancel₀ c.ne_zero, one_mul]
    · intro h
      calc d.rep x.val = (c : K)⁻¹ * ((c : K) * d.rep x.val) := by
            rw [← mul_assoc, inv_mul_cancel₀ c.ne_zero, one_mul]
        _ = (c : K)⁻¹ * (a : K) := by rw [h]
        _ = ((c⁻¹ : Kˣ) : K) * (a : K) := by rw [Units.val_inv_eq_inv_val]
  · rintro ⟨a, rfl⟩
    refine ⟨c * a, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.smul_apply,
      Units.smul_def, smul_eq_mul, Units.val_mul]
    exact mul_right_inj' c.ne_zero

/-- A presentation `A = (D, {t_f}_{f ∈ D})` consists of a nonempty set `D ⊆ ℙ(V*)`
    of retained directions and admissible refill points `t_f ∈ X` with `f(t_f) ≠ 0`. -/
structure Presentation (K V : Type*) [Field K] [Fintype K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V] where
  dirs : Finset (Direction K V)
  dirs_nonempty : dirs.Nonempty
  refill : Direction K V → Nonzero V
  refill_admissible : ∀ d ∈ dirs, d.rep (refill d).val ≠ 0

namespace Presentation

variable (A : Presentation K V)

/-- Number of retained directions `n = |D|`. -/
def numDirs : ℕ := A.dirs.card

/-- The padded block `P_d` of direction `d` in presentation `A`. -/
noncomputable def padded (d : Direction K V) : Finset (Nonzero V) :=
  paddedBlock d (A.refill d)

/-- The nonzero unit `d.rep (t_d) ∈ Kˣ` for `d ∈ A.dirs`. -/
noncomputable def refillUnit (d : Direction K V) (hd : d ∈ A.dirs) : Kˣ :=
  Units.mk0 (d.rep (A.refill d).val) (A.refill_admissible d hd)

/-- The intact endpoint block `H_{d, d(t_d)}` sharing the unique point `t_d` with `P_d`. -/
noncomputable def endpointIntact (d : Direction K V) (hd : d ∈ A.dirs) : Finset (Nonzero V) :=
  intactBlock d (A.refillUnit d hd)

/-- Whether an intact level `H_{d, a}` is a center of direction `d` (i.e., `a ≠ d(t_d)`). -/
def isCenterUnit (d : Direction K V) (hd : d ∈ A.dirs) (a : Kˣ) : Prop :=
  a ≠ A.refillUnit d hd

/-- The parallel class of `q` blocks associated to direction `d`. -/
noncomputable def classBlocks (d : Direction K V) : Finset (Finset (Nonzero V)) :=
  insert (A.padded d) ((Finset.univ : Finset Kˣ).image (fun a => intactBlock d a))

/-- The unordered block family `F(A)` of presentation `A`. -/
noncomputable def blocks : Finset (Finset (Nonzero V)) :=
  A.dirs.biUnion (fun d => A.classBlocks d)

/-- Detection support `A(a) = {h ∈ D_A | h(a) ≠ 0}` of a nonzero point `a ∈ X`. -/
noncomputable def detectionSupport (a : Nonzero V) : Finset (Direction K V) :=
  A.dirs.filter (fun h => h.rep a.val ≠ 0)

lemma mem_classBlocks_padded (d : Direction K V) : A.padded d ∈ A.classBlocks d :=
  Finset.mem_insert_self _ _

lemma mem_classBlocks_intact (d : Direction K V) (a : Kˣ) :
    intactBlock d a ∈ A.classBlocks d :=
  Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)

lemma mem_blocks_of_mem_classBlocks {d : Direction K V} (hd : d ∈ A.dirs)
    {B : Finset (Nonzero V)} (hB : B ∈ A.classBlocks d) : B ∈ A.blocks :=
  Finset.mem_biUnion.mpr ⟨d, hd, hB⟩

lemma mem_blocks_padded {d : Direction K V} (hd : d ∈ A.dirs) :
    A.padded d ∈ A.blocks :=
  A.mem_blocks_of_mem_classBlocks hd (A.mem_classBlocks_padded d)

lemma mem_blocks_intact {d : Direction K V} (hd : d ∈ A.dirs) (a : Kˣ) :
    intactBlock d a ∈ A.blocks :=
  A.mem_blocks_of_mem_classBlocks hd (A.mem_classBlocks_intact d a)

lemma mem_blocks_endpointIntact {d : Direction K V} (hd : d ∈ A.dirs) :
    A.endpointIntact d hd ∈ A.blocks :=
  A.mem_blocks_intact hd (A.refillUnit d hd)

end Presentation

/-- An abstract unordered block-family isomorphism `Φ : A → B` is a bijection `Φ : X ≃ X`
    carrying `F(A)` onto `F(B)`. No preservation of directions, parallel classes, refills,
    or intact-vs-padded labels is assumed. -/
structure BlockIso (A B : Presentation K V) where
  toEquiv : Nonzero V ≃ Nonzero V
  map_blocks : A.blocks.image (Finset.map toEquiv.toEmbedding) = B.blocks

namespace BlockIso

variable {A B C : Presentation K V}

/-- Image of a single block under `Φ`. -/
def mapBlock (Φ : BlockIso A B) (blk : Finset (Nonzero V)) : Finset (Nonzero V) :=
  blk.map Φ.toEquiv.toEmbedding

lemma mapBlock_mem (Φ : BlockIso A B) {blk : Finset (Nonzero V)} (h : blk ∈ A.blocks) :
    Φ.mapBlock blk ∈ B.blocks := by
  rw [← Φ.map_blocks]
  exact Finset.mem_image.mpr ⟨blk, h, rfl⟩

lemma mapBlock_injective (Φ : BlockIso A B) : Function.Injective Φ.mapBlock := by
  intro b₁ b₂ h
  ext x
  have hx : Φ.toEquiv x ∈ Φ.mapBlock b₁ ↔ Φ.toEquiv x ∈ Φ.mapBlock b₂ := by rw [h]
  simpa [mapBlock] using hx

lemma mapBlock_inter (Φ : BlockIso A B) (b₁ b₂ : Finset (Nonzero V)) :
    Φ.mapBlock (b₁ ∩ b₂) = Φ.mapBlock b₁ ∩ Φ.mapBlock b₂ := by
  ext y
  simp only [mapBlock, Finset.mem_map, Finset.mem_inter, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨x, h1, rfl⟩, ⟨x, h2, rfl⟩⟩
  · rintro ⟨⟨x₁, h1, rfl⟩, ⟨x₂, h2, h12⟩⟩
    have hx : x₁ = x₂ := Φ.toEquiv.injective h12.symm
    subst hx
    exact ⟨x₁, ⟨h1, h2⟩, rfl⟩

lemma card_mapBlock (Φ : BlockIso A B) (blk : Finset (Nonzero V)) :
    (Φ.mapBlock blk).card = blk.card :=
  Finset.card_map _

lemma card_mapBlock_inter (Φ : BlockIso A B) (b₁ b₂ : Finset (Nonzero V)) :
    (Φ.mapBlock b₁ ∩ Φ.mapBlock b₂).card = (b₁ ∩ b₂).card := by
  rw [← Φ.mapBlock_inter, Φ.card_mapBlock]

lemma mapBlock_disjoint_iff (Φ : BlockIso A B) (b₁ b₂ : Finset (Nonzero V)) :
    Disjoint (Φ.mapBlock b₁) (Φ.mapBlock b₂) ↔ Disjoint b₁ b₂ := by
  rw [Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_iff_inter_eq_empty,
    ← Φ.mapBlock_inter]
  exact Finset.map_eq_empty

/-- Identity isomorphism. -/
def refl (A : Presentation K V) : BlockIso A A where
  toEquiv := Equiv.refl _
  map_blocks := by
    ext blk
    simp

/-- Inverse isomorphism. -/
def symm (Φ : BlockIso A B) : BlockIso B A where
  toEquiv := Φ.toEquiv.symm
  map_blocks := by
    ext blk
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨b', hb', rfl⟩
      rw [← Φ.map_blocks] at hb'
      rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
      have : (b.map Φ.toEquiv.toEmbedding).map Φ.toEquiv.symm.toEmbedding = b := by
        ext x
        simp
      rwa [this]
    · intro hblk
      refine ⟨Φ.mapBlock blk, Φ.mapBlock_mem hblk, ?_⟩
      ext x
      simp [mapBlock]

/-- Composition of block-family isomorphisms. -/
def trans (Φ : BlockIso A B) (Ψ : BlockIso B C) : BlockIso A C where
  toEquiv := Φ.toEquiv.trans Ψ.toEquiv
  map_blocks := by
    rw [← Ψ.map_blocks, ← Φ.map_blocks, Finset.image_image]
    refine Finset.image_congr fun blk _ => ?_
    ext y
    simp only [Function.comp_apply, Finset.mem_map, Equiv.toEmbedding_apply, Equiv.trans_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Φ.toEquiv x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩

/-- Extension of `Φ : X ≃ X` to `V ≃ V` fixing `0`. -/
def extendZero (Φ : BlockIso A B) : Equiv.Perm V where
  toFun x := if hx : x = 0 then 0 else (Φ.toEquiv ⟨x, hx⟩).val
  invFun y := if hy : y = 0 then 0 else (Φ.toEquiv.symm ⟨y, hy⟩).val
  left_inv x := by
    by_cases hx : x = 0
    · simp [hx]
    · have hne : (Φ.toEquiv ⟨x, hx⟩).val ≠ 0 := (Φ.toEquiv ⟨x, hx⟩).property
      simp [hx, hne]
  right_inv y := by
    by_cases hy : y = 0
    · simp [hy]
    · have hne : (Φ.toEquiv.symm ⟨y, hy⟩).val ≠ 0 := (Φ.toEquiv.symm ⟨y, hy⟩).property
      simp [hy, hne]

/-- A direction `d ∈ A.dirs` is *flipped* by `Φ` if `Φ(P_d)` is an intact nonzero hyperplane
    in `B`. -/
def isFlipped (Φ : BlockIso A B) (d : Direction K V) : Prop :=
  ∃ d' ∈ B.dirs, ∃ a : Kˣ, Φ.mapBlock (A.padded d) = intactBlock d' a

/-- A direction `d ∈ A.dirs` is *unflipped* by `Φ` if `Φ(P_d)` is a padded block in `B`. -/
def isUnflipped (Φ : BlockIso A B) (d : Direction K V) : Prop :=
  ∃ d' ∈ B.dirs, Φ.mapBlock (A.padded d) = B.padded d'

/-- The set `S ⊆ D_A` of flipped directions of `Φ`. -/
noncomputable def flippedDirs (Φ : BlockIso A B) : Finset (Direction K V) :=
  A.dirs.filter (fun d => Φ.isFlipped d)

/-- An isomorphism is *unflipped* if `S = ∅` (no direction flips). -/
def IsUnflippedIso (Φ : BlockIso A B) : Prop :=
  Φ.flippedDirs = ∅

/-- The set `R = {t_f : f ∈ S}` of distinct source refills on flipped classes. -/
noncomputable def flippedRefills (Φ : BlockIso A B) : Finset (Nonzero V) :=
  Φ.flippedDirs.image A.refill

end BlockIso

end BlocksAndPresentations

section ShiftedCycles

variable {V : Type*} [AddCommGroup V] [DecidableEq V]

/-- The `(k + 1)`-cycle `T_{r₁,...,rₖ} = (0 r₁ ... rₖ) ∈ Sym(V)`.
    For `rs = []`, this is the identity permutation. -/
def cyclePerm (rs : List (Nonzero V)) : Equiv.Perm V :=
  (0 :: rs.map Subtype.val).formPerm

/-- The shifted `(k + 1)`-cycle `C_{r₁,...,rₖ}(x) = T_{r₁,...,rₖ}(x) - r₁` on `V`,
    with `C_∅ = id_V`. -/
def shiftedCycleV (rs : List (Nonzero V)) : Equiv.Perm V :=
  match rs with
  | [] => 1
  | r₁ :: _ => (cyclePerm rs).trans (Equiv.subRight r₁.val)

omit [DecidableEq V] in
lemma cyclePerm_nodup {rs : List (Nonzero V)} (hnd : rs.Nodup) :
    (0 :: rs.map Subtype.val).Nodup := by
  rw [List.nodup_cons]
  refine ⟨?_, hnd.map Subtype.val_injective⟩
  intro h0
  rcases List.mem_map.mp h0 with ⟨r, _, hr⟩
  exact r.property hr

lemma shiftedCycleV_zero {rs : List (Nonzero V)} (hnd : rs.Nodup) :
    shiftedCycleV rs 0 = 0 := by
  cases rs with
  | nil => rfl
  | cons r₁ rest =>
    simp only [shiftedCycleV, Equiv.trans_apply, Equiv.subRight_apply, cyclePerm, List.map_cons]
    have hnd' : (0 :: r₁.val :: rest.map Subtype.val).Nodup := by
      simpa using cyclePerm_nodup hnd
    rw [List.formPerm_apply_head 0 r₁.val (rest.map Subtype.val) hnd', sub_self]

/-- Restriction of the shifted `(k + 1)`-cycle `C_{r₁,...,rₖ}` to `X = V \ {0}`. -/
def shiftedCycle {rs : List (Nonzero V)} (hnd : rs.Nodup) : Equiv.Perm (Nonzero V) where
  toFun x := ⟨shiftedCycleV rs x.val, fun h => x.property ((shiftedCycleV rs).injective (h.trans (shiftedCycleV_zero hnd).symm))⟩
  invFun y := ⟨(shiftedCycleV rs).symm y.val, fun h => y.property (by
    have := congrArg (shiftedCycleV rs) h
    simpa [shiftedCycleV_zero hnd] using this)⟩
  left_inv x := Subtype.ext ((shiftedCycleV rs).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((shiftedCycleV rs).apply_symm_apply y.val)

/-- The exceptional swap `S_p = C_p` on `V` sending `0 ↦ 0`, `p ↦ -p`, and `x ↦ x - p`
    for `x ∉ {0, p}`. -/
def exceptionalSwapV (p : Nonzero V) : Equiv.Perm V :=
  shiftedCycleV [p]

/-- The exceptional swap `S_p = C_p` restricted to `X = V \ {0}`. -/
def exceptionalSwap (p : Nonzero V) : Equiv.Perm (Nonzero V) :=
  shiftedCycle (List.nodup_singleton p)

lemma exceptionalSwapV_apply_self (p : Nonzero V) :
    exceptionalSwapV p p.val = -p.val := by
  simp only [exceptionalSwapV, shiftedCycleV, cyclePerm, List.map_cons, List.map_nil,
    Equiv.trans_apply, Equiv.subRight_apply]
  have h : ([0, p.val] : List V).formPerm p.val = 0 := by
    simp [List.formPerm_cons_cons, Equiv.swap_apply_right]
  rw [h, zero_sub]

lemma exceptionalSwapV_apply_of_ne (p : Nonzero V) {x : V} (hx0 : x ≠ 0) (hxp : x ≠ p.val) :
    exceptionalSwapV p x = x - p.val := by
  simp only [exceptionalSwapV, shiftedCycleV, cyclePerm, List.map_cons, List.map_nil,
    Equiv.trans_apply, Equiv.subRight_apply]
  have h : ([0, p.val] : List V).formPerm x = x := by
    apply List.formPerm_apply_of_not_mem
    simp [hx0, hxp]
  rw [h]

end ShiftedCycles

end AffineRigidity
