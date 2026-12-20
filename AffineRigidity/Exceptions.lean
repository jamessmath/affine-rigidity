import AffineRigidity.Uniqueness
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation

set_option linter.unusedSectionVars false

/-!
# Section 6 — Exactness of the Admissible Regime (`Affine_Rigidity_v2_1.pdf`)

Formalizes both boundary counterexamples demonstrating exactness of the admissible regime
`(q ≥ 3 ∧ d ≥ 3) ∨ (q = 2 ∧ d ≥ 4)`:
* **Theorem 6.1** (`AG(3, 2)` counterexample at `D = 0` and `D = 1`):
  Explicit presentation `(t₁,...,t₇) = (1,3,2,4,1,3,2)` and permutation `π = (2 3)(5 7)`
  yielding a `BlockIso` for both `n = 7` (`D = 0`) and `n = 6` (`D = 1 < (2 - 1) * 2^1`),
  while `π ∉ ΓL(3, 2)` and `π ≠ L ∘ S_a` for all `L ∈ ΓL(3, 2)` and `a ∈ X`.
* **Proposition 6.2** (Planar non-extension in `AG(2, 9)`):
  Explicit `𝔽₉` field and non-Frobenius `𝔽₃`-linear bijection `G = (g, g)` on `𝔽₉²`
  preserving all 4 `𝔽₃`-defined hyperplane partitions (`n = 4, D = 6 < 8`) which is neither
  semilinear over `𝔽₉` nor of the form `L ∘ S_a`, plus disjoint padded blocks across distinct
  classes in `d = 2`.
-/

namespace AffineRigidity

section AG32Counterexample

abbrev V32 := Fin 3 → ZMod 2

/-- Over `ZMod 2`, the canonical representative of `Projectivization.mk (ZMod 2) f hf` is `f` itself
    because `(ZMod 2)ˣ` is trivial. -/
lemma rep_mk_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {f : Module.Dual (ZMod 2) V} (hf : f ≠ 0) :
    (Projectivization.mk (ZMod 2) f hf).rep = f := by
  obtain ⟨c, hc⟩ := Direction.exists_unit_smul_rep (K := ZMod 2) (V := V) hf rfl
  have hc1 : c = 1 := by
    apply Units.ext
    have h := c.ne_zero
    fin_cases c
    simp_all
  simpa [hc1] using hc

/-- Binary-expansion vectors `{1, ..., 7} ↪ X = 𝔽₂³ \ {0}`. -/
def v1 : Nonzero V32 := ⟨![1, 0, 0], by decide⟩
def v2 : Nonzero V32 := ⟨![0, 1, 0], by decide⟩
def v3 : Nonzero V32 := ⟨![1, 1, 0], by decide⟩
def v4 : Nonzero V32 := ⟨![0, 0, 1], by decide⟩
def v5 : Nonzero V32 := ⟨![1, 0, 1], by decide⟩
def v6 : Nonzero V32 := ⟨![0, 1, 1], by decide⟩
def v7 : Nonzero V32 := ⟨![1, 1, 1], by decide⟩

/-- Dot product linear functional on `V32`. -/
def dot32 (w : V32) : Module.Dual (ZMod 2) V32 where
  toFun x := w 0 * x 0 + w 1 * x 1 + w 2 * x 2
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma dot32_ne_zero {w : Nonzero V32} : dot32 w.val ≠ 0 := by
  intro h
  have h0 : w.val 0 = 0 := by
    have := congrFun (congrArg DFunLike.coe h) ![1, 0, 0]
    simpa [dot32] using this
  have h1 : w.val 1 = 0 := by
    have := congrFun (congrArg DFunLike.coe h) ![0, 1, 0]
    simpa [dot32] using this
  have h2 : w.val 2 = 0 := by
    have := congrFun (congrArg DFunLike.coe h) ![0, 0, 1]
    simpa [dot32] using this
  apply w.property
  funext i
  fin_cases i <;> simp [h0, h1, h2]

/-- Projective direction `dir32 w` associated to nonzero `w ∈ V32`. -/
def dir32 (w : Nonzero V32) : Direction (ZMod 2) V32 :=
  Projectivization.mk (ZMod 2) (dot32 w.val) dot32_ne_zero

lemma dir32_rep (w : Nonzero V32) : (dir32 w).rep = dot32 w.val :=
  rep_mk_zmod2 dot32_ne_zero

lemma dir32_injective : Function.Injective dir32 := by
  intro w₁ w₂ h
  have hrep : dot32 w₁.val = dot32 w₂.val := by
    rw [← dir32_rep w₁, ← dir32_rep w₂, h]
  apply Subtype.ext
  funext i
  fin_cases i
  · simpa [dot32] using congrFun (congrArg DFunLike.coe hrep) ![1, 0, 0]
  · simpa [dot32] using congrFun (congrArg DFunLike.coe hrep) ![0, 1, 0]
  · simpa [dot32] using congrFun (congrArg DFunLike.coe hrep) ![0, 0, 1]

/-- Exhaustion of all 7 nonzero vectors of `𝔽₂³ \ {0}`. -/
lemma nonzero_V32_cases (x : Nonzero V32) :
    x = v1 ∨ x = v2 ∨ x = v3 ∨ x = v4 ∨ x = v5 ∨ x = v6 ∨ x = v7 := by
  rcases x with ⟨f, hf⟩
  have h0 : f 0 = 0 ∨ f 0 = 1 := by generalize f 0 = c; fin_cases c <;> simp
  have h1 : f 1 = 0 ∨ f 1 = 1 := by generalize f 1 = c; fin_cases c <;> simp
  have h2 : f 2 = 0 ∨ f 2 = 1 := by generalize f 2 = c; fin_cases c <;> simp
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exfalso; apply hf; funext i; fin_cases i <;> simp [h0, h1, h2]
  · right; right; right; left; apply Subtype.ext; funext i; fin_cases i <;> simp [v4, h0, h1, h2]
  · right; left; apply Subtype.ext; funext i; fin_cases i <;> simp [v2, h0, h1, h2]
  · right; right; right; right; right; left; apply Subtype.ext; funext i; fin_cases i <;> simp [v6, h0, h1, h2]
  · left; apply Subtype.ext; funext i; fin_cases i <;> simp [v1, h0, h1, h2]
  · right; right; right; right; left; apply Subtype.ext; funext i; fin_cases i <;> simp [v5, h0, h1, h2]
  · right; right; left; apply Subtype.ext; funext i; fin_cases i <;> simp [v3, h0, h1, h2]
  · right; right; right; right; right; right; apply Subtype.ext; funext i; fin_cases i <;> simp [v7, h0, h1, h2]

open scoped Classical in
/-- Refill assignment `(t₁, t₂, t₃, t₄, t₅, t₆, t₇) = (1, 3, 2, 4, 1, 3, 2)`. -/
noncomputable def ag32Refill (d : Direction (ZMod 2) V32) : Nonzero V32 :=
  if d = dir32 v1 then v1
  else if d = dir32 v2 then v3
  else if d = dir32 v3 then v2
  else if d = dir32 v4 then v4
  else if d = dir32 v5 then v1
  else if d = dir32 v6 then v3
  else v2

private lemma ag32Refill_v1 : ag32Refill (dir32 v1) = v1 := by simp [ag32Refill]
private lemma ag32Refill_v2 : ag32Refill (dir32 v2) = v3 := by
  have h21 : dir32 v2 ≠ dir32 v1 := fun h => (by decide : v2 ≠ v1) (dir32_injective h)
  simp [ag32Refill, h21]
private lemma ag32Refill_v3 : ag32Refill (dir32 v3) = v2 := by
  have h31 : dir32 v3 ≠ dir32 v1 := fun h => (by decide : v3 ≠ v1) (dir32_injective h)
  have h32 : dir32 v3 ≠ dir32 v2 := fun h => (by decide : v3 ≠ v2) (dir32_injective h)
  simp [ag32Refill, h31, h32]
private lemma ag32Refill_v4 : ag32Refill (dir32 v4) = v4 := by
  have h41 : dir32 v4 ≠ dir32 v1 := fun h => (by decide : v4 ≠ v1) (dir32_injective h)
  have h42 : dir32 v4 ≠ dir32 v2 := fun h => (by decide : v4 ≠ v2) (dir32_injective h)
  have h43 : dir32 v4 ≠ dir32 v3 := fun h => (by decide : v4 ≠ v3) (dir32_injective h)
  simp [ag32Refill, h41, h42, h43]
private lemma ag32Refill_v5 : ag32Refill (dir32 v5) = v1 := by
  have h51 : dir32 v5 ≠ dir32 v1 := fun h => (by decide : v5 ≠ v1) (dir32_injective h)
  have h52 : dir32 v5 ≠ dir32 v2 := fun h => (by decide : v5 ≠ v2) (dir32_injective h)
  have h53 : dir32 v5 ≠ dir32 v3 := fun h => (by decide : v5 ≠ v3) (dir32_injective h)
  have h54 : dir32 v5 ≠ dir32 v4 := fun h => (by decide : v5 ≠ v4) (dir32_injective h)
  simp [ag32Refill, h51, h52, h53, h54]
private lemma ag32Refill_v6 : ag32Refill (dir32 v6) = v3 := by
  have h61 : dir32 v6 ≠ dir32 v1 := fun h => (by decide : v6 ≠ v1) (dir32_injective h)
  have h62 : dir32 v6 ≠ dir32 v2 := fun h => (by decide : v6 ≠ v2) (dir32_injective h)
  have h63 : dir32 v6 ≠ dir32 v3 := fun h => (by decide : v6 ≠ v3) (dir32_injective h)
  have h64 : dir32 v6 ≠ dir32 v4 := fun h => (by decide : v6 ≠ v4) (dir32_injective h)
  have h65 : dir32 v6 ≠ dir32 v5 := fun h => (by decide : v6 ≠ v5) (dir32_injective h)
  simp [ag32Refill, h61, h62, h63, h64, h65]
private lemma ag32Refill_v7 : ag32Refill (dir32 v7) = v2 := by
  have h71 : dir32 v7 ≠ dir32 v1 := fun h => (by decide : v7 ≠ v1) (dir32_injective h)
  have h72 : dir32 v7 ≠ dir32 v2 := fun h => (by decide : v7 ≠ v2) (dir32_injective h)
  have h73 : dir32 v7 ≠ dir32 v3 := fun h => (by decide : v7 ≠ v3) (dir32_injective h)
  have h74 : dir32 v7 ≠ dir32 v4 := fun h => (by decide : v7 ≠ v4) (dir32_injective h)
  have h75 : dir32 v7 ≠ dir32 v5 := fun h => (by decide : v7 ≠ v5) (dir32_injective h)
  have h76 : dir32 v7 ≠ dir32 v6 := fun h => (by decide : v7 ≠ v6) (dir32_injective h)
  simp [ag32Refill, h71, h72, h73, h74, h75, h76]

open scoped Classical in
/-- The full 7-direction presentation in `AG(3, 2)` (`n = 7, D = 0`). -/
noncomputable def ag32Full : Presentation (ZMod 2) V32 where
  dirs := {dir32 v1, dir32 v2, dir32 v3, dir32 v4, dir32 v5, dir32 v6, dir32 v7}
  dirs_nonempty := ⟨dir32 v1, by simp⟩
  refill := ag32Refill
  refill_admissible := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [dir32_rep, ag32Refill_v1]; decide
    · rw [dir32_rep, ag32Refill_v2]; decide
    · rw [dir32_rep, ag32Refill_v3]; decide
    · rw [dir32_rep, ag32Refill_v4]; decide
    · rw [dir32_rep, ag32Refill_v5]; decide
    · rw [dir32_rep, ag32Refill_v6]; decide
    · rw [dir32_rep, ag32Refill_v7]; decide

open scoped Classical in
/-- The 6-direction presentation in `AG(3, 2)` obtained by deleting direction 4 (`n = 6, D = 1`). -/
noncomputable def ag32Del4 : Presentation (ZMod 2) V32 where
  dirs := {dir32 v1, dir32 v2, dir32 v3, dir32 v5, dir32 v6, dir32 v7}
  dirs_nonempty := ⟨dir32 v1, by simp⟩
  refill := ag32Refill
  refill_admissible := by
    intro d hd
    apply ag32Full.refill_admissible d
    simp only [ag32Full, Finset.mem_insert, Finset.mem_singleton] at hd ⊢
    tauto

lemma ag32Full_card_dirs : ag32Full.dirs.card = 7 := by
  classical
  have h : ag32Full.dirs = ({v1, v2, v3, v4, v5, v6, v7} : Finset (Nonzero V32)).image dir32 := by
    ext d; simp [ag32Full]
  rw [h, Finset.card_image_of_injective _ dir32_injective]
  decide

lemma ag32Del4_card_dirs : ag32Del4.dirs.card = 6 := by
  classical
  have h : ag32Del4.dirs = ({v1, v2, v3, v5, v6, v7} : Finset (Nonzero V32)).image dir32 := by
    ext d; simp [ag32Del4]
  rw [h, Finset.card_image_of_injective _ dir32_injective]
  decide

/-- The exceptional permutation `π = (2 3)(5 7) ∈ Sym(X)`. -/
def pi32 : Equiv.Perm (Nonzero V32) :=
  Equiv.swap v2 v3 * Equiv.swap v5 v7

lemma pi32_v1 : pi32 v1 = v1 := by decide
lemma pi32_v2 : pi32 v2 = v3 := by decide
lemma pi32_v3 : pi32 v3 = v2 := by decide
lemma pi32_v4 : pi32 v4 = v4 := by decide
lemma pi32_v5 : pi32 v5 = v7 := by decide
lemma pi32_v6 : pi32 v6 = v6 := by decide
lemma pi32_v7 : pi32 v7 = v5 := by decide

/-- Explicit enumeration of the 14 blocks as 4-element `Finset (Nonzero V32)`s. -/
private lemma pad_v1 : paddedBlock (dir32 v1) v1 = {v1, v2, v4, v6} := by
  ext x; rcases nonzero_V32_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [paddedBlock, puncturedKer, dir32_rep] <;> decide
private lemma int_v1 : intactBlock (dir32 v1) 1 = {v1, v3, v5, v7} := by
  ext x; rcases nonzero_V32_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [intactBlock, dir32_rep] <;> decide
private lemma pad_v2 : paddedBlock (dir32 v2) v3 = {v1, v3, v4, v5} := by
  ext x; rcases nonzero_V32_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [paddedBlock, puncturedKer, dir32_rep] <;> decide
private lemma int_v2 : intactBlock (dir32 v2) 1 = {v2, v3, v6, v7} := by
  ext x; rcases nonzero_V32_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [intactBlock, dir32_rep] <;> decide
private lemma pad_v3 : paddedBlock (dir32 v3) v2 = {v2, v3, v4, v7} := by
  ext x; rcases nonzero_V32_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [paddedBlock, puncturedKer, dir32_rep] <;> decide
private lemma int_v3 : intactBlock (dir32 v3) 1 = {v1, v2, v5, v6} := by
  ext x; rcases nonzero_V32_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [intactBlock, dir32_rep] <;> decide
private lemma pad_v4 : paddedBlock (dir32 v4) v4 = {v1, v2, v3, v4} := by
  ext x; rcases nonzero_V32_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [paddedBlock, puncturedKer, dir32_rep] <;> decide
private lemma int_v4 : intactBlock (dir32 v4) 1 = {v4, v5, v6, v7} := by
  ext x; rcases nonzero_V32_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [intactBlock, dir32_rep] <;> decide
private lemma pad_v5 : paddedBlock (dir32 v5) v1 = {v1, v2, v5, v7} := by
  ext x; rcases nonzero_V32_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [paddedBlock, puncturedKer, dir32_rep] <;> decide
private lemma int_v5 : intactBlock (dir32 v5) 1 = {v1, v3, v4, v6} := by
  ext x; rcases nonzero_V32_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [intactBlock, dir32_rep] <;> decide
private lemma pad_v6 : paddedBlock (dir32 v6) v3 = {v1, v3, v6, v7} := by
  ext x; rcases nonzero_V32_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [paddedBlock, puncturedKer, dir32_rep] <;> decide
private lemma int_v6 : intactBlock (dir32 v6) 1 = {v2, v3, v4, v5} := by
  ext x; rcases nonzero_V32_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [intactBlock, dir32_rep] <;> decide
private lemma pad_v7 : paddedBlock (dir32 v7) v2 = {v2, v3, v5, v6} := by
  ext x; rcases nonzero_V32_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [paddedBlock, puncturedKer, dir32_rep] <;> decide
private lemma int_v7 : intactBlock (dir32 v7) 1 = {v1, v2, v4, v7} := by
  ext x; rcases nonzero_V32_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [intactBlock, dir32_rep] <;> decide

private lemma map_4 (a b c d : Nonzero V32) :
    ({a, b, c, d} : Finset (Nonzero V32)).map pi32.toEmbedding = {pi32 a, pi32 b, pi32 c, pi32 d} := by
  ext x; simp

/-- Exact action of `π = (2 3)(5 7)` on all 14 blocks (2 fixed + 6 disjoint 2-cycles). -/
private lemma pi32_blk_1 : ({v1, v2, v4, v6} : Finset _).map pi32.toEmbedding = {v1, v3, v4, v6} := by
  rw [map_4, pi32_v1, pi32_v2, pi32_v4, pi32_v6]
private lemma pi32_blk_2 : ({v1, v3, v4, v6} : Finset _).map pi32.toEmbedding = {v1, v2, v4, v6} := by
  rw [map_4, pi32_v1, pi32_v3, pi32_v4, pi32_v6]
private lemma pi32_blk_3 : ({v1, v2, v4, v7} : Finset _).map pi32.toEmbedding = {v1, v3, v4, v5} := by
  rw [map_4, pi32_v1, pi32_v2, pi32_v4, pi32_v7]
private lemma pi32_blk_4 : ({v1, v3, v4, v5} : Finset _).map pi32.toEmbedding = {v1, v2, v4, v7} := by
  rw [map_4, pi32_v1, pi32_v3, pi32_v4, pi32_v5]
private lemma pi32_blk_5 : ({v1, v2, v5, v6} : Finset _).map pi32.toEmbedding = {v1, v3, v6, v7} := by
  rw [map_4, pi32_v1, pi32_v2, pi32_v5, pi32_v6]; ext x; simp; tauto
private lemma pi32_blk_6 : ({v1, v3, v6, v7} : Finset _).map pi32.toEmbedding = {v1, v2, v5, v6} := by
  rw [map_4, pi32_v1, pi32_v3, pi32_v6, pi32_v7]; ext x; simp; tauto
private lemma pi32_blk_7 : ({v1, v2, v5, v7} : Finset _).map pi32.toEmbedding = {v1, v3, v5, v7} := by
  rw [map_4, pi32_v1, pi32_v2, pi32_v5, pi32_v7]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
private lemma pi32_blk_8 : ({v1, v3, v5, v7} : Finset _).map pi32.toEmbedding = {v1, v2, v5, v7} := by
  rw [map_4, pi32_v1, pi32_v3, pi32_v5, pi32_v7]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
private lemma pi32_blk_9 : ({v2, v3, v4, v5} : Finset _).map pi32.toEmbedding = {v2, v3, v4, v7} := by
  rw [map_4, pi32_v2, pi32_v3, pi32_v4, pi32_v5]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
private lemma pi32_blk_10 : ({v2, v3, v4, v7} : Finset _).map pi32.toEmbedding = {v2, v3, v4, v5} := by
  rw [map_4, pi32_v2, pi32_v3, pi32_v4, pi32_v7]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
private lemma pi32_blk_11 : ({v2, v3, v5, v6} : Finset _).map pi32.toEmbedding = {v2, v3, v6, v7} := by
  rw [map_4, pi32_v2, pi32_v3, pi32_v5, pi32_v6]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
private lemma pi32_blk_12 : ({v2, v3, v6, v7} : Finset _).map pi32.toEmbedding = {v2, v3, v5, v6} := by
  rw [map_4, pi32_v2, pi32_v3, pi32_v6, pi32_v7]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
private lemma pi32_blk_13 : ({v1, v2, v3, v4} : Finset _).map pi32.toEmbedding = {v1, v2, v3, v4} := by
  rw [map_4, pi32_v1, pi32_v2, pi32_v3, pi32_v4]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
private lemma pi32_blk_14 : ({v4, v5, v6, v7} : Finset _).map pi32.toEmbedding = {v4, v5, v6, v7} := by
  rw [map_4, pi32_v4, pi32_v5, pi32_v6, pi32_v7]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma classBlocks_dir32 (A : Presentation (ZMod 2) V32) (w : Nonzero V32) :
    A.classBlocks (dir32 w) =
      {paddedBlock (dir32 w) (A.refill (dir32 w)), intactBlock (dir32 w) 1} := by
  ext b
  simp only [Presentation.classBlocks, Presentation.padded, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨a, rfl⟩)
    · exact Or.inl rfl
    · right
      have ha : a = 1 := by
        apply Units.ext
        have h := a.ne_zero
        fin_cases a
        simp_all
      rw [ha]
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨1, rfl⟩

private lemma ag32Full_blocks_list :
    ag32Full.blocks =
      { {v1, v2, v4, v6}, {v1, v3, v5, v7},
        {v1, v3, v4, v5}, {v2, v3, v6, v7},
        {v2, v3, v4, v7}, {v1, v2, v5, v6},
        {v1, v2, v3, v4}, {v4, v5, v6, v7},
        {v1, v2, v5, v7}, {v1, v3, v4, v6},
        {v1, v3, v6, v7}, {v2, v3, v4, v5},
        {v2, v3, v5, v6}, {v1, v2, v4, v7} } := by
  unfold Presentation.blocks ag32Full
  simp only [Finset.biUnion_insert, Finset.singleton_biUnion, classBlocks_dir32]
  simp only [ag32Refill_v1, ag32Refill_v2, ag32Refill_v3, ag32Refill_v4,
    ag32Refill_v5, ag32Refill_v6, ag32Refill_v7,
    pad_v1, int_v1, pad_v2, int_v2, pad_v3, int_v3, pad_v4, int_v4,
    pad_v5, int_v5, pad_v6, int_v6, pad_v7, int_v7]
  ext b
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

private lemma ag32Del4_blocks_list :
    ag32Del4.blocks =
      { {v1, v2, v4, v6}, {v1, v3, v5, v7},
        {v1, v3, v4, v5}, {v2, v3, v6, v7},
        {v2, v3, v4, v7}, {v1, v2, v5, v6},
        {v1, v2, v5, v7}, {v1, v3, v4, v6},
        {v1, v3, v6, v7}, {v2, v3, v4, v5},
        {v2, v3, v5, v6}, {v1, v2, v4, v7} } := by
  unfold Presentation.blocks ag32Del4
  simp only [Finset.biUnion_insert, Finset.singleton_biUnion, classBlocks_dir32]
  simp only [ag32Refill_v1, ag32Refill_v2, ag32Refill_v3,
    ag32Refill_v5, ag32Refill_v6, ag32Refill_v7,
    pad_v1, int_v1, pad_v2, int_v2, pad_v3, int_v3,
    pad_v5, int_v5, pad_v6, int_v6, pad_v7, int_v7]
  ext b
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- **Theorem 6.1 (Part 1a)**: `π = (2 3)(5 7)` is an automorphism of the full 14-block
    `AG(3, 2)` presentation (`n = 7, D = 0`). -/
def ag32FullIso : BlockIso ag32Full ag32Full where
  toEquiv := pi32
  map_blocks := by
    rw [ag32Full_blocks_list]
    simp only [Finset.image_insert, Finset.image_singleton,
      pi32_blk_1, pi32_blk_2, pi32_blk_3, pi32_blk_4, pi32_blk_5, pi32_blk_6,
      pi32_blk_7, pi32_blk_8, pi32_blk_9, pi32_blk_10, pi32_blk_11, pi32_blk_12,
      pi32_blk_13, pi32_blk_14]
    ext b
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

/-- **Theorem 6.1 (Part 1b)**: `π = (2 3)(5 7)` is an automorphism of the 12-block
    `AG(3, 2)` presentation obtained by deleting direction 4 (`n = 6, D = 1`). -/
def ag32Del4Iso : BlockIso ag32Del4 ag32Del4 where
  toEquiv := pi32
  map_blocks := by
    rw [ag32Del4_blocks_list]
    simp only [Finset.image_insert, Finset.image_singleton,
      pi32_blk_1, pi32_blk_2, pi32_blk_3, pi32_blk_4, pi32_blk_5, pi32_blk_6,
      pi32_blk_7, pi32_blk_8, pi32_blk_9, pi32_blk_10, pi32_blk_11, pi32_blk_12]
    ext b
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

/-- **Theorem 6.1 (Part 2)**: `π` is NOT semilinear (equivalently not linear over `𝔽₂`). -/
theorem ag32_pi32_not_semilinear :
    ¬ ∃ L : SemilinearAuto (ZMod 2) V32, ∀ x : Nonzero V32, (pi32 x).val = L.toEquiv x.val := by
  rintro ⟨L, hL⟩
  have h14 : v1.val + v4.val = v5.val := by decide
  have hadd : L.toEquiv v5.val = L.toEquiv v1.val + L.toEquiv v4.val := by
    rw [← h14, map_add]
  rw [← hL v5, ← hL v1, ← hL v4, pi32_v5, pi32_v1, pi32_v4] at hadd
  exact (by decide : v7.val ≠ v1.val + v4.val) hadd

/-- **Theorem 6.1 (Part 3)**: `π` is NOT of the form `L ∘ S_a` for any `L ∈ ΓL(3, 2)`
    and `a ∈ X = 𝔽₂³ \ {0}`. -/
theorem ag32_pi32_not_semilinear_swap :
    ¬ ∃ (L : SemilinearAuto (ZMod 2) V32) (a : Nonzero V32),
        ∀ x : Nonzero V32, (pi32 x).val = L.toEquiv (exceptionalSwapV a x.val) := by
  rintro ⟨L, a, hL⟩
  have hLa : L.toEquiv a.val = (pi32 a).val := by
    have ha := hL a
    rw [exceptionalSwapV_apply_self, show -a.val = a.val by funext i; simp [CharTwo.neg_eq]] at ha
    exact ha.symm
  have hLx : ∀ x : Nonzero V32, x ≠ a → L.toEquiv x.val = (pi32 x).val + (pi32 a).val := by
    intro x hxa
    have hx := hL x
    rw [exceptionalSwapV_apply_of_ne a x.property (fun h => hxa (Subtype.ext h)),
      map_sub, hLa] at hx
    funext i
    have hi := congrFun hx i
    simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    linear_combination -hi
  have htriple : ∀ x y z : Nonzero V32, x.val + y.val = z.val →
      x ≠ a → y ≠ a → z ≠ a →
      (pi32 x).val + (pi32 y).val + (pi32 z).val = (pi32 a).val := by
    intro x y z hxyz hxa hya hza
    have hadd : L.toEquiv z.val = L.toEquiv x.val + L.toEquiv y.val := by
      rw [← hxyz, map_add]
    rw [hLx x hxa, hLx y hya, hLx z hza] at hadd
    funext i
    have hi := congrFun hadd i
    simp only [Pi.add_apply] at hi ⊢
    have h2 : ∀ t : ZMod 2, t + t = 0 := fun t => by fin_cases t <;> decide
    calc (pi32 x).val i + (pi32 y).val i + (pi32 z).val i
        = ((pi32 x).val i + (pi32 a).val i + ((pi32 y).val i + (pi32 a).val i)) +
          ((pi32 z).val i + (pi32 a).val i) + (pi32 a).val i -
          ((pi32 a).val i + (pi32 a).val i) - ((pi32 a).val i + (pi32 a).val i) := by ring
      _ = (pi32 a).val i := by rw [← hi, h2, h2]; ring
  rcases nonzero_V32_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := htriple v3 v4 v7 (by decide) (by decide) (by decide) (by decide)
    exact (by decide : (pi32 v3).val + (pi32 v4).val + (pi32 v7).val ≠ (pi32 v1).val) h
  · have h := htriple v1 v4 v5 (by decide) (by decide) (by decide) (by decide)
    exact (by decide : (pi32 v1).val + (pi32 v4).val + (pi32 v5).val ≠ (pi32 v2).val) h
  · have h := htriple v2 v4 v6 (by decide) (by decide) (by decide) (by decide)
    exact (by decide : (pi32 v2).val + (pi32 v4).val + (pi32 v6).val ≠ (pi32 v3).val) h
  · have h := htriple v1 v2 v3 (by decide) (by decide) (by decide) (by decide)
    exact (by decide : (pi32 v1).val + (pi32 v2).val + (pi32 v3).val ≠ (pi32 v4).val) h
  · have h := htriple v1 v2 v3 (by decide) (by decide) (by decide) (by decide)
    exact (by decide : (pi32 v1).val + (pi32 v2).val + (pi32 v3).val ≠ (pi32 v5).val) h
  · have h := htriple v1 v2 v3 (by decide) (by decide) (by decide) (by decide)
    exact (by decide : (pi32 v1).val + (pi32 v2).val + (pi32 v3).val ≠ (pi32 v6).val) h
  · have h := htriple v1 v2 v3 (by decide) (by decide) (by decide) (by decide)
    exact (by decide : (pi32 v1).val + (pi32 v2).val + (pi32 v3).val ≠ (pi32 v7).val) h

end AG32Counterexample

section AG29PlanarNonExtension

/-- Explicit field `𝔽₉ = 𝔽₃[i]/(i² + 1)` as pairs `(a, b) : ZMod 3 × ZMod 3`. -/
structure F9 where
  re : ZMod 3
  im : ZMod 3
  deriving DecidableEq

lemma F9.ext_iff {x y : F9} : x = y ↔ x.re = y.re ∧ x.im = y.im := by
  cases x; cases y; simp

lemma F9.ext {x y : F9} (hre : x.re = y.re) (him : x.im = y.im) : x = y :=
  F9.ext_iff.mpr ⟨hre, him⟩

instance : Fintype F9 where
  elems := (Finset.univ ×ˢ Finset.univ).map
    ⟨fun p : ZMod 3 × ZMod 3 => ⟨p.1, p.2⟩, fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by cases h; rfl⟩
  complete x := by
    simp only [Finset.mem_map, Finset.mem_product, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨(x.re, x.im), rfl⟩

lemma card_F9 : Fintype.card F9 = 9 := by decide

instance : Zero F9 := ⟨⟨0, 0⟩⟩
instance : One F9 := ⟨⟨1, 0⟩⟩
instance : Add F9 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg F9 := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub F9 := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul F9 := ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

def F9.norm (x : F9) : ZMod 3 := x.re * x.re + x.im * x.im

/-- In `ZMod 3`, every nonzero element is its own inverse, so `x⁻¹ = (norm x) • conj(x)`. -/
instance : Inv F9 := ⟨fun x => ⟨x.re * F9.norm x, -x.im * F9.norm x⟩⟩

@[simp] lemma F9.zero_re : (0 : F9).re = 0 := rfl
@[simp] lemma F9.zero_im : (0 : F9).im = 0 := rfl
@[simp] lemma F9.one_re : (1 : F9).re = 1 := rfl
@[simp] lemma F9.one_im : (1 : F9).im = 0 := rfl
@[simp] lemma F9.add_re (x y : F9) : (x + y).re = x.re + y.re := rfl
@[simp] lemma F9.add_im (x y : F9) : (x + y).im = x.im + y.im := rfl
@[simp] lemma F9.neg_re (x : F9) : (-x).re = -x.re := rfl
@[simp] lemma F9.neg_im (x : F9) : (-x).im = -x.im := rfl
@[simp] lemma F9.sub_re (x y : F9) : (x - y).re = x.re - y.re := rfl
@[simp] lemma F9.sub_im (x y : F9) : (x - y).im = x.im - y.im := rfl
@[simp] lemma F9.mul_re (x y : F9) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] lemma F9.mul_im (x y : F9) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] lemma F9.inv_re (x : F9) : x⁻¹.re = x.re * F9.norm x := rfl
@[simp] lemma F9.inv_im (x : F9) : x⁻¹.im = -x.im * F9.norm x := rfl

instance : Field F9 where
  add_assoc a b c := F9.ext (by simp [add_assoc]) (by simp [add_assoc])
  zero_add a := F9.ext (by simp) (by simp)
  add_zero a := F9.ext (by simp) (by simp)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := F9.ext (by simp) (by simp)
  add_comm a b := F9.ext (by simp [add_comm]) (by simp [add_comm])
  sub_eq_add_neg a b := F9.ext (by simp [sub_eq_add_neg]) (by simp [sub_eq_add_neg])
  mul_assoc a b c := F9.ext (by simp; ring) (by simp; ring)
  one_mul a := F9.ext (by simp) (by simp)
  mul_one a := F9.ext (by simp) (by simp)
  left_distrib a b c := F9.ext (by simp; ring) (by simp; ring)
  right_distrib a b c := F9.ext (by simp; ring) (by simp; ring)
  zero_mul a := F9.ext (by simp) (by simp)
  mul_zero a := F9.ext (by simp) (by simp)
  mul_comm a b := F9.ext (by simp; ring) (by simp; ring)
  exists_pair_ne := ⟨0, 1, by decide⟩
  inv_zero := F9.ext (by simp [F9.norm]) (by simp [F9.norm])
  mul_inv_cancel := by
    rintro ⟨a, b⟩ hne
    apply F9.ext
    · simp only [F9.mul_re, F9.inv_re, F9.inv_im, F9.one_re, F9.norm]
      fin_cases a <;> fin_cases b
      · exact absurd rfl hne
      all_goals decide
    · simp only [F9.mul_im, F9.inv_re, F9.inv_im, F9.one_im, F9.norm]
      ring
  nnqsmul := _
  qsmul := _

/-- Non-Frobenius `𝔽₃`-linear bijection `g : F9 ≃+ F9` fixing `1`: `g(a, b) = (a + b, b)`. -/
def gF9 : F9 ≃+ F9 where
  toFun x := ⟨x.re + x.im, x.im⟩
  invFun y := ⟨y.re - y.im, y.im⟩
  left_inv x := F9.ext (by simp) rfl
  right_inv y := F9.ext (by simp) rfl
  map_add' x y := F9.ext (by simp; ring) rfl

lemma gF9_apply_one : gF9 1 = 1 := by decide
lemma gF9_smul_zmod3 (c : ZMod 3) (x : F9) : gF9 (⟨c, 0⟩ * x) = ⟨c, 0⟩ * gF9 x :=
  F9.ext (by simp [gF9]; ring) (by simp [gF9])

/-- Coordinatewise bijection `G(x₀, x₁) = (g(x₀), g(x₁))` on `𝔽₉²`. -/
def G29 : (Fin 2 → F9) ≃+ (Fin 2 → F9) where
  toFun x i := gF9 (x i)
  invFun y i := gF9.symm (y i)
  left_inv x := funext fun i => gF9.symm_apply_apply (x i)
  right_inv y := funext fun i => gF9.apply_symm_apply (y i)
  map_add' x y := funext fun i => map_add gF9 (x i) (y i)

/-- `G29` preserves every `𝔽₃`-linear hyperplane partition `f(x) = a` (`f(G(x)) = g(f(x))`). -/
lemma G29_preserves_F3_functional (c₀ c₁ : ZMod 3) (x : Fin 2 → F9) :
    ⟨c₀, 0⟩ * G29 x 0 + ⟨c₁, 0⟩ * G29 x 1 =
      gF9 (⟨c₀, 0⟩ * x 0 + ⟨c₁, 0⟩ * x 1) := by
  rw [map_add, gF9_smul_zmod3, gF9_smul_zmod3]
  rfl

/-- **Proposition 6.2 (Part 1a — Non-semilinearity of `G = (g, g)`)**:
    `G29` is NOT semilinear over `𝔽₉`. -/
theorem ag29_G29_not_semilinear :
    ¬ ∃ L : SemilinearAuto F9 (Fin 2 → F9),
        ∀ x : Nonzero (Fin 2 → F9), G29 x.val = L.toEquiv x.val := by
  rintro ⟨L, hL⟩
  let e0 : Nonzero (Fin 2 → F9) := ⟨![1, 0], by decide⟩
  let iF9 : F9 := ⟨0, 1⟩
  let ie0 : Nonzero (Fin 2 → F9) := ⟨iF9 • e0.val, by decide⟩
  let neg_e0 : Nonzero (Fin 2 → F9) := ⟨(iF9 * iF9) • e0.val, by decide⟩
  have hLe0 : L.toEquiv e0.val = e0.val := by
    rw [← hL e0]; decide
  have hLi : L.aut iF9 = gF9 iF9 := by
    have h1 := hL ie0
    change G29 (iF9 • e0.val) = L.toEquiv (iF9 • e0.val) at h1
    rw [L.map_smul', hLe0] at h1
    have h0 := congrFun h1 0
    simpa [G29, e0, iF9, gF9] using h0.symm
  have hLi2 : L.aut (iF9 * iF9) = gF9 (iF9 * iF9) := by
    have h1 := hL neg_e0
    change G29 ((iF9 * iF9) • e0.val) = L.toEquiv ((iF9 * iF9) • e0.val) at h1
    rw [L.map_smul', hLe0] at h1
    have h0 := congrFun h1 0
    simpa [G29, e0, iF9, gF9] using h0.symm
  have hmul : gF9 (iF9 * iF9) = gF9 iF9 * gF9 iF9 := by
    rw [← hLi2, ← hLi, map_mul]
  exact (by decide : gF9 (iF9 * iF9) ≠ gF9 iF9 * gF9 iF9) hmul

/-- **Proposition 6.2 (Part 1b — Non-single-swap of `G = (g, g)`)**:
    `G29` is NOT of the form `L ∘ S_a` for any `L ∈ ΓL(2, 9)` and `a ∈ X = 𝔽₉² \ {0}`. -/
theorem ag29_G29_not_semilinear_swap :
    ¬ ∃ (L : SemilinearAuto F9 (Fin 2 → F9)) (a : Nonzero (Fin 2 → F9)),
        ∀ x : Nonzero (Fin 2 → F9), G29 x.val = L.toEquiv (exceptionalSwapV a x.val) := by
  rintro ⟨L, a, hL⟩
  let Δ : (Fin 2 → F9) →+ (Fin 2 → F9) :=
    G29.toAddMonoidHom - L.toEquiv.toAddMonoidHom
  let c₀ : Fin 2 → F9 := -L.toEquiv a.val
  have hsub : Finset.univ \ ({0, a.val} : Finset (Fin 2 → F9)) ⊆
      Finset.univ.filter (fun x : Fin 2 → F9 => Δ x = c₀) := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hx
    have h1 := hL ⟨x, hx.1⟩
    rw [exceptionalSwapV_apply_of_ne a hx.1 hx.2, map_sub] at h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Δ, c₀, AddMonoidHom.sub_apply,
      AddEquiv.coe_toAddMonoidHom]
    rw [h1]
    abel
  have hcardV : Fintype.card (Fin 2 → F9) = 81 := by
    rw [Fintype.card_fun, Fintype.card_fin, card_F9]
    norm_num
  have hE : ({0, a.val} : Finset (Fin 2 → F9)).card ≤ 2 := Finset.card_le_two
  have hgt : Fintype.card (Fin 2 → F9) <
      2 * (Finset.univ.filter (fun x : Fin 2 → F9 => Δ x = c₀)).card := by
    have h1 : (Finset.univ \ ({0, a.val} : Finset (Fin 2 → F9))).card ≤
        (Finset.univ.filter (fun x : Fin 2 → F9 => Δ x = c₀)).card := Finset.card_le_card hsub
    have h2 : (Finset.univ \ ({0, a.val} : Finset (Fin 2 → F9))).card =
        Fintype.card (Fin 2 → F9) - ({0, a.val} : Finset (Fin 2 → F9)).card := by
      rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ]
    omega
  have hc0 : c₀ = 0 := (addMonoidHom_eq_zero_of_card_eq_const_gt_half Δ c₀ hgt).2
  have hLa0 : L.toEquiv a.val = 0 := neg_eq_zero.mp hc0
  exact a.property (L.toEquiv.injective (hLa0.trans (map_zero L.toEquiv).symm))

/-- **Proposition 6.2 (Part 2 — Disjoint padded blocks in `d = 2`)**:
    In `AG(2, 9)`, two distinct directions `[e₁*]` and `[e₂*]` with admissible refills
    `t₁ = (1, 1)` and `t₂ = (1, i)` have disjoint padded blocks `P_{e₁*} ∩ P_{e₂*} = ∅`. -/
theorem ag29_disjoint_paddedBlocks :
    let d₁ : Direction F9 (Fin 2 → F9) :=
      Projectivization.mk F9 (LinearMap.proj (0 : Fin 2)) (by
        intro h; have := congrFun (congrArg DFunLike.coe h) ![1, 0]; simp at this)
    let d₂ : Direction F9 (Fin 2 → F9) :=
      Projectivization.mk F9 (LinearMap.proj (1 : Fin 2)) (by
        intro h; have := congrFun (congrArg DFunLike.coe h) ![0, 1]; simp at this)
    let t₁ : Nonzero (Fin 2 → F9) := ⟨![1, 1], by decide⟩
    let t₂ : Nonzero (Fin 2 → F9) := ⟨![1, ⟨0, 1⟩], by decide⟩
    d₁ ≠ d₂ ∧ d₁.rep t₁.val ≠ 0 ∧ d₂.rep t₂.val ≠ 0 ∧
    Disjoint (paddedBlock d₁ t₁) (paddedBlock d₂ t₂) := by
  intro d₁ d₂ t₁ t₂
  have hd1_zero : ∀ x : Fin 2 → F9, d₁.rep x = 0 ↔ x 0 = 0 :=
    fun x => (Direction.apply_eq_zero_iff (K := F9) (d := d₁) _ rfl x).symm
  have hd2_zero : ∀ x : Fin 2 → F9, d₂.rep x = 0 ↔ x 1 = 0 :=
    fun x => (Direction.apply_eq_zero_iff (K := F9) (d := d₂) _ rfl x).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have h0 : d₁.rep ![0, 1] = 0 := (hd1_zero ![0, 1]).mpr rfl
    rw [heq] at h0
    exact (by decide : (1 : F9) ≠ 0) ((hd2_zero ![0, 1]).mp h0)
  · intro h; exact (by decide : (1 : F9) ≠ 0) ((hd1_zero t₁.val).mp h)
  · intro h; exact (by decide : (⟨0, 1⟩ : F9) ≠ 0) ((hd2_zero t₂.val).mp h)
  · rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [paddedBlock, puncturedKer, Finset.mem_insert, Finset.mem_filter,
      Finset.mem_univ, true_and] at h1 h2
    rcases h1 with rfl | hx1 <;> rcases h2 with hxeq | hx2
    · exact (by decide : t₁ ≠ t₂) hxeq
    · exact (by decide : (1 : F9) ≠ 0) ((hd2_zero t₁.val).mp hx2)
    · rw [hxeq] at hx1
      exact (by decide : (1 : F9) ≠ 0) ((hd1_zero t₂.val).mp hx1)
    · have h0 : x.val 0 = 0 := (hd1_zero x.val).mp hx1
      have h1' : x.val 1 = 0 := (hd2_zero x.val).mp hx2
      exact x.property (funext fun i => by fin_cases i <;> simp [h0, h1'])

/-- `𝔽₃`-linear functional `x ↦ c₀ * x₀ + c₁ * x₁` on `𝔽₉²`. -/
def f3Func (c₀ c₁ : ZMod 3) : Module.Dual F9 (Fin 2 → F9) where
  toFun x := ⟨c₀, 0⟩ * x 0 + ⟨c₁, 0⟩ * x 1
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' a x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma f3Func_ne_zero {c₀ c₁ : ZMod 3} (h : c₀ ≠ 0 ∨ c₁ ≠ 0) : f3Func c₀ c₁ ≠ 0 := by
  intro h0
  rcases h with hc0 | hc1
  · have := congrFun (congrArg DFunLike.coe h0) ![1, 0]
    simp only [f3Func, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_one, mul_zero, add_zero] at this
    exact hc0 (congrArg F9.re this)
  · have := congrFun (congrArg DFunLike.coe h0) ![0, 1]
    simp only [f3Func, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_one, mul_zero, zero_add] at this
    exact hc1 (congrArg F9.re this)

/-- The four projective directions `ℙ(𝔽₃²) ⊂ ℙ((𝔽₉²)*)`. -/
def d29_0 : Direction F9 (Fin 2 → F9) := Projectivization.mk F9 (f3Func 1 0) (f3Func_ne_zero (Or.inl (by decide)))
def d29_1 : Direction F9 (Fin 2 → F9) := Projectivization.mk F9 (f3Func 0 1) (f3Func_ne_zero (Or.inr (by decide)))
def d29_2 : Direction F9 (Fin 2 → F9) := Projectivization.mk F9 (f3Func 1 1) (f3Func_ne_zero (Or.inl (by decide)))
def d29_3 : Direction F9 (Fin 2 → F9) := Projectivization.mk F9 (f3Func 1 2) (f3Func_ne_zero (Or.inl (by decide)))

/-- Restriction of `G29` to nonzero points `X = 𝔽₉² \ {0}`. -/
def G29Nonzero : Equiv.Perm (Nonzero (Fin 2 → F9)) where
  toFun x := ⟨G29 x.val, fun h => x.property (G29.injective (h.trans (map_zero G29).symm))⟩
  invFun y := ⟨G29.symm y.val, fun h => y.property (G29.symm.injective (h.trans (map_zero G29.symm).symm))⟩
  left_inv x := Subtype.ext (G29.symm_apply_apply x.val)
  right_inv y := Subtype.ext (G29.apply_symm_apply y.val)

/-- For any `𝔽₃`-defined direction `d = [f3Func c₀ c₁]`, `G29Nonzero` preserves `puncturedKer d`
    and permutes the intact levels `{intactBlock d a | a : F9ˣ}`. -/
private lemma G29_maps_f3_dir {c₀ c₁ : ZMod 3} (h : c₀ ≠ 0 ∨ c₁ ≠ 0) :
    let d := Projectivization.mk F9 (f3Func c₀ c₁) (f3Func_ne_zero h)
    ∃ u : Equiv.Perm F9ˣ,
      (∀ x : Nonzero (Fin 2 → F9), d.rep (G29Nonzero x).val = 0 ↔ d.rep x.val = 0) ∧
      (∀ (a : F9ˣ), (intactBlock d a).map G29Nonzero.toEmbedding = intactBlock d (u a)) := by
  intro d
  obtain ⟨c, hc⟩ := Direction.exists_unit_smul_rep (d := d) (f3Func_ne_zero h) rfl
  -- d.rep x = c⁻¹ * f3Func c₀ c₁ x
  have hd_val : ∀ x : Fin 2 → F9, d.rep x = (c⁻¹ : F9ˣ) * f3Func c₀ c₁ x := by
    intro x
    have hx := congrFun (congrArg DFunLike.coe hc) x
    simp only [LinearMap.smul_apply, Units.smul_def, smul_eq_mul] at hx
    calc d.rep x = (c : F9)⁻¹ * ((c : F9) * d.rep x) := by
          rw [← mul_assoc, inv_mul_cancel₀ c.ne_zero, one_mul]
      _ = (c⁻¹ : F9ˣ) * f3Func c₀ c₁ x := by rw [hx, Units.val_inv_eq_inv_val]
  have hcomm : ∀ x : Fin 2 → F9, d.rep (G29 x) = (c⁻¹ : F9ˣ) * gF9 ((c : F9) * d.rep x) := by
    intro x
    rw [hd_val (G29 x), hd_val x]
    have hinv : (c : F9) * ((c⁻¹ : F9ˣ) * f3Func c₀ c₁ x) = f3Func c₀ c₁ x := by
      rw [← mul_assoc, Units.val_inv_eq_inv_val, mul_inv_cancel₀ c.ne_zero, one_mul]
    rw [hinv]
    congr 1
    exact G29_preserves_F3_functional c₀ c₁ x
  -- Define unit permutation u(a) = c⁻¹ * gF9(c * a)
  let uFun : F9ˣ → F9ˣ := fun a =>
    Units.mk0 ((c⁻¹ : F9ˣ) * gF9 ((c : F9) * (a : F9))) (by
      apply mul_ne_zero (Units.ne_zero _)
      intro hg0
      have hca0 : (c : F9) * (a : F9) = 0 := gF9.injective (hg0.trans (map_zero gF9).symm)
      exact mul_ne_zero c.ne_zero a.ne_zero hca0)
  have hu_inj : Function.Injective uFun := by
    intro a₁ a₂ heq
    have hv := congrArg Units.val heq
    simp only [uFun, Units.val_mk0] at hv
    have hg := mul_left_cancel₀ (Units.ne_zero c⁻¹) hv
    have hc' := gF9.injective hg
    exact Units.ext (mul_left_cancel₀ c.ne_zero hc')
  let u : Equiv.Perm F9ˣ := Equiv.ofBijective uFun ⟨hu_inj, Finite.injective_iff_surjective.mp hu_inj⟩
  refine ⟨u, ?_, ?_⟩
  · intro x
    change d.rep (G29 x.val) = 0 ↔ d.rep x.val = 0
    rw [hcomm x.val]
    constructor
    · intro h0
      have hg0 : gF9 ((c : F9) * d.rep x.val) = 0 :=
        (mul_eq_zero.mp h0).resolve_left (Units.ne_zero _)
      have hca0 : (c : F9) * d.rep x.val = 0 := gF9.injective (hg0.trans (map_zero gF9).symm)
      exact (mul_eq_zero.mp hca0).resolve_left c.ne_zero
    · intro h0
      rw [h0, mul_zero, map_zero, mul_zero]
  · intro a
    ext y
    simp only [intactBlock, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      change d.rep (G29 x.val) = (u a : F9)
      rw [hcomm x.val, hx]
      rfl
    · intro hy
      refine ⟨G29Nonzero.symm y, ?_, Equiv.apply_symm_apply _ y⟩
      have h1 : d.rep y.val = (c⁻¹ : F9ˣ) * gF9 ((c : F9) * d.rep (G29Nonzero.symm y).val) := by
        have := hcomm (G29Nonzero.symm y).val
        simpa [G29Nonzero] using this
      rw [hy] at h1
      change (uFun a : F9) = _ at h1
      simp only [uFun, Units.val_mk0] at h1
      have hg := mul_left_cancel₀ (Units.ne_zero c⁻¹) h1
      have hc' := gF9.injective hg
      exact (mul_left_cancel₀ c.ne_zero hc').symm

open scoped Classical in
/-- Explicit 4-direction presentation `ag29Source` in `AG(2, 9)` (`n = 4, D = 6 < 8`)
    retaining `ℙ(𝔽₃²) = {d29_0, d29_1, d29_2, d29_3}`. -/
noncomputable def ag29Source : Presentation F9 (Fin 2 → F9) where
  dirs := {d29_0, d29_1, d29_2, d29_3}
  dirs_nonempty := ⟨d29_0, by simp⟩
  refill d :=
    if d = d29_0 then ⟨![1, 0], by decide⟩
    else if d = d29_1 then ⟨![0, 1], by decide⟩
    else if d = d29_2 then ⟨![1, 0], by decide⟩
    else ⟨![1, 0], by decide⟩
  refill_admissible d hd := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    have h01 : d29_0 ≠ d29_1 := by
      intro h
      have h0 : d29_0.rep ![0, 1] = 0 := (Direction.apply_eq_zero_iff (K := F9) (d := d29_0) _ rfl _).mp (by decide)
      rw [h] at h0
      exact (by decide : f3Func 0 1 ![0, 1] ≠ 0) ((Direction.apply_eq_zero_iff (K := F9) (d := d29_1) _ rfl _).mpr h0)
    have h02 : d29_0 ≠ d29_2 := by
      intro h
      have h0 : d29_0.rep ![0, 1] = 0 := (Direction.apply_eq_zero_iff (K := F9) (d := d29_0) _ rfl _).mp (by decide)
      rw [h] at h0
      exact (by decide : f3Func 1 1 ![0, 1] ≠ 0) ((Direction.apply_eq_zero_iff (K := F9) (d := d29_2) _ rfl _).mpr h0)
    have h03 : d29_0 ≠ d29_3 := by
      intro h
      have h0 : d29_0.rep ![0, 1] = 0 := (Direction.apply_eq_zero_iff (K := F9) (d := d29_0) _ rfl _).mp (by decide)
      rw [h] at h0
      exact (by decide : f3Func 1 2 ![0, 1] ≠ 0) ((Direction.apply_eq_zero_iff (K := F9) (d := d29_3) _ rfl _).mpr h0)
    have h12 : d29_1 ≠ d29_2 := by
      intro h
      have h0 : d29_1.rep ![1, 0] = 0 := (Direction.apply_eq_zero_iff (K := F9) (d := d29_1) _ rfl _).mp (by decide)
      rw [h] at h0
      exact (by decide : f3Func 1 1 ![1, 0] ≠ 0) ((Direction.apply_eq_zero_iff (K := F9) (d := d29_2) _ rfl _).mpr h0)
    have h13 : d29_1 ≠ d29_3 := by
      intro h
      have h0 : d29_1.rep ![1, 0] = 0 := (Direction.apply_eq_zero_iff (K := F9) (d := d29_1) _ rfl _).mp (by decide)
      rw [h] at h0
      exact (by decide : f3Func 1 2 ![1, 0] ≠ 0) ((Direction.apply_eq_zero_iff (K := F9) (d := d29_3) _ rfl _).mpr h0)
    have h23 : d29_2 ≠ d29_3 := by
      intro h
      have h0 : d29_2.rep ![1, ⟨2, 0⟩] = 0 := (Direction.apply_eq_zero_iff (K := F9) (d := d29_2) _ rfl _).mp (by decide)
      rw [h] at h0
      exact (by decide : f3Func 1 2 ![1, ⟨2, 0⟩] ≠ 0) ((Direction.apply_eq_zero_iff (K := F9) (d := d29_3) _ rfl _).mpr h0)
    rcases hd with rfl | rfl | rfl | rfl
    · simp only [↓reduceIte]
      intro h0
      exact (by decide : f3Func 1 0 ![1, 0] ≠ 0) ((Direction.apply_eq_zero_iff (K := F9) (d := d29_0) _ rfl _).mpr h0)
    · simp only [h01.symm, ↓reduceIte]
      intro h0
      exact (by decide : f3Func 0 1 ![0, 1] ≠ 0) ((Direction.apply_eq_zero_iff (K := F9) (d := d29_1) _ rfl _).mpr h0)
    · simp only [h02.symm, h12.symm, ↓reduceIte]
      intro h0
      exact (by decide : f3Func 1 1 ![1, 0] ≠ 0) ((Direction.apply_eq_zero_iff (K := F9) (d := d29_2) _ rfl _).mpr h0)
    · simp only [h03.symm, h13.symm, h23.symm, ↓reduceIte]
      intro h0
      exact (by decide : f3Func 1 2 ![1, 0] ≠ 0) ((Direction.apply_eq_zero_iff (K := F9) (d := d29_3) _ rfl _).mpr h0)

/-- Transported target presentation `ag29Target = G29(ag29Source)` in `AG(2, 9)`. -/
noncomputable def ag29Target : Presentation F9 (Fin 2 → F9) where
  dirs := ag29Source.dirs
  dirs_nonempty := ag29Source.dirs_nonempty
  refill d := G29Nonzero (ag29Source.refill d)
  refill_admissible d hd := by
    have hadm := ag29Source.refill_admissible d hd
    simp only [ag29Source, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · obtain ⟨_, hker, _⟩ := G29_maps_f3_dir (c₀ := 1) (c₁ := 0) (Or.inl (by decide))
      exact fun h0 => hadm ((hker _).mp h0)
    · obtain ⟨_, hker, _⟩ := G29_maps_f3_dir (c₀ := 0) (c₁ := 1) (Or.inr (by decide))
      exact fun h0 => hadm ((hker _).mp h0)
    · obtain ⟨_, hker, _⟩ := G29_maps_f3_dir (c₀ := 1) (c₁ := 1) (Or.inl (by decide))
      exact fun h0 => hadm ((hker _).mp h0)
    · obtain ⟨_, hker, _⟩ := G29_maps_f3_dir (c₀ := 1) (c₁ := 2) (Or.inl (by decide))
      exact fun h0 => hadm ((hker _).mp h0)

open scoped Classical in
lemma ag29Source_card_dirs : ag29Source.dirs.card = 4 := by
  have h01 : d29_0 ≠ d29_1 := by
    intro h
    have h0 : d29_0.rep ![0, 1] = 0 := (Direction.apply_eq_zero_iff (K := F9) (d := d29_0) _ rfl _).mp (by decide)
    rw [h] at h0
    exact (by decide : f3Func 0 1 ![0, 1] ≠ 0) ((Direction.apply_eq_zero_iff (K := F9) (d := d29_1) _ rfl _).mpr h0)
  have h02 : d29_0 ≠ d29_2 := by
    intro h
    have h0 : d29_0.rep ![0, 1] = 0 := (Direction.apply_eq_zero_iff (K := F9) (d := d29_0) _ rfl _).mp (by decide)
    rw [h] at h0
    exact (by decide : f3Func 1 1 ![0, 1] ≠ 0) ((Direction.apply_eq_zero_iff (K := F9) (d := d29_2) _ rfl _).mpr h0)
  have h03 : d29_0 ≠ d29_3 := by
    intro h
    have h0 : d29_0.rep ![0, 1] = 0 := (Direction.apply_eq_zero_iff (K := F9) (d := d29_0) _ rfl _).mp (by decide)
    rw [h] at h0
    exact (by decide : f3Func 1 2 ![0, 1] ≠ 0) ((Direction.apply_eq_zero_iff (K := F9) (d := d29_3) _ rfl _).mpr h0)
  have h12 : d29_1 ≠ d29_2 := by
    intro h
    have h0 : d29_1.rep ![1, 0] = 0 := (Direction.apply_eq_zero_iff (K := F9) (d := d29_1) _ rfl _).mp (by decide)
    rw [h] at h0
    exact (by decide : f3Func 1 1 ![1, 0] ≠ 0) ((Direction.apply_eq_zero_iff (K := F9) (d := d29_2) _ rfl _).mpr h0)
  have h13 : d29_1 ≠ d29_3 := by
    intro h
    have h0 : d29_1.rep ![1, 0] = 0 := (Direction.apply_eq_zero_iff (K := F9) (d := d29_1) _ rfl _).mp (by decide)
    rw [h] at h0
    exact (by decide : f3Func 1 2 ![1, 0] ≠ 0) ((Direction.apply_eq_zero_iff (K := F9) (d := d29_3) _ rfl _).mpr h0)
  have h23 : d29_2 ≠ d29_3 := by
    intro h
    have h0 : d29_2.rep ![1, ⟨2, 0⟩] = 0 := (Direction.apply_eq_zero_iff (K := F9) (d := d29_2) _ rfl _).mp (by decide)
    rw [h] at h0
    exact (by decide : f3Func 1 2 ![1, ⟨2, 0⟩] ≠ 0) ((Direction.apply_eq_zero_iff (K := F9) (d := d29_3) _ rfl _).mpr h0)
  change ({d29_0, d29_1, d29_2, d29_3} : Finset _).card = 4
  rw [Finset.card_insert_of_not_mem (by simp [h01, h02, h03]),
    Finset.card_insert_of_not_mem (by simp [h12, h13]),
    Finset.card_insert_of_not_mem (by simp [h23]), Finset.card_singleton]

/-- **Proposition 6.2 (Explicit 4-Direction `BlockIso` Witness in `AG(2, 9)`)**:
    `G29Nonzero` is a genuine abstract `BlockIso ag29Source ag29Target` on `n = 4` directions
    (`D = 10 - 4 = 6 < 8 = (9 - 1) * 9^0`) preserving every padded block (unflipped), yet
    neither semilinear over `𝔽₉` nor of the form `L ∘ S_a`. -/
noncomputable def ag29Iso : BlockIso ag29Source ag29Target where
  toEquiv := G29Nonzero
  map_blocks := by
    have hclass_of_f3 : ∀ {c₀ c₁ : ZMod 3} (h : c₀ ≠ 0 ∨ c₁ ≠ 0),
        let d := Projectivization.mk F9 (f3Func c₀ c₁) (f3Func_ne_zero h)
        (ag29Source.classBlocks d).image (Finset.map G29Nonzero.toEmbedding) =
          ag29Target.classBlocks d := by
      intro c₀ c₁ h d
      obtain ⟨u, hker, hint⟩ := G29_maps_f3_dir h
      have hpad : (ag29Source.padded d).map G29Nonzero.toEmbedding = ag29Target.padded d := by
        ext y
        simp only [Presentation.padded, paddedBlock, puncturedKer, Finset.mem_map,
          Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.toEmbedding_apply, ag29Target]
        constructor
        · rintro ⟨x, rfl | hx0, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ((hker x).mpr hx0)
        · rintro (rfl | hy0)
          · exact ⟨ag29Source.refill d, Or.inl rfl, rfl⟩
          · refine ⟨G29Nonzero.symm y, Or.inr ?_, Equiv.apply_symm_apply _ y⟩
            exact (hker (G29Nonzero.symm y)).mp (by simpa using hy0)
      ext blk
      simp only [Presentation.classBlocks, Finset.image_insert, Finset.mem_insert,
        Finset.mem_image, Finset.mem_univ, true_and, hpad]
      constructor
      · rintro (rfl | ⟨b, ⟨a, rfl⟩, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨u a, (hint a).symm⟩
      · rintro (rfl | ⟨b, rfl⟩)
        · exact Or.inl rfl
        · refine Or.inr ⟨intactBlock d (u.symm b), ⟨u.symm b, rfl⟩, ?_⟩
          rw [hint (u.symm b), Equiv.apply_symm_apply]
    have hclass : ∀ d ∈ ag29Source.dirs,
        (ag29Source.classBlocks d).image (Finset.map G29Nonzero.toEmbedding) =
          ag29Target.classBlocks d := by
      intro d hd
      simp only [ag29Source, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact hclass_of_f3 (c₀ := 1) (c₁ := 0) (Or.inl (by decide))
      · exact hclass_of_f3 (c₀ := 0) (c₁ := 1) (Or.inr (by decide))
      · exact hclass_of_f3 (c₀ := 1) (c₁ := 1) (Or.inl (by decide))
      · exact hclass_of_f3 (c₀ := 1) (c₁ := 2) (Or.inl (by decide))
    unfold Presentation.blocks
    have hbi : (ag29Source.dirs.biUnion (fun d => ag29Source.classBlocks d)).image
          (Finset.map G29Nonzero.toEmbedding) =
        ag29Source.dirs.biUnion (fun d =>
          (ag29Source.classBlocks d).image (Finset.map G29Nonzero.toEmbedding)) := by
      ext blk
      simp only [Finset.mem_image, Finset.mem_biUnion]
      constructor
      · rintro ⟨b, ⟨d, hd, hbd⟩, rfl⟩; exact ⟨d, hd, b, hbd, rfl⟩
      · rintro ⟨d, hd, b, hbd, rfl⟩; exact ⟨b, ⟨d, hd, hbd⟩, rfl⟩
    rw [hbi]
    exact Finset.biUnion_congr rfl hclass

/-- `ag29Iso` maps every padded block of `ag29Source` to the corresponding padded block of `ag29Target`. -/
theorem ag29Iso_isUnflipped (d : Direction F9 (Fin 2 → F9)) (hd : d ∈ ag29Source.dirs) :
    ag29Iso.isUnflipped d := by
  refine ⟨d, hd, ?_⟩
  have hpad_of_f3 : ∀ {c₀ c₁ : ZMod 3} (h : c₀ ≠ 0 ∨ c₁ ≠ 0),
      let dir := Projectivization.mk F9 (f3Func c₀ c₁) (f3Func_ne_zero h)
      ag29Iso.mapBlock (ag29Source.padded dir) = ag29Target.padded dir := by
    intro c₀ c₁ h dir
    obtain ⟨_, hker, _⟩ := G29_maps_f3_dir h
    ext y
    simp only [BlockIso.mapBlock, ag29Iso, Presentation.padded, paddedBlock, puncturedKer,
      Finset.mem_map, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply, ag29Target]
    constructor
    · rintro ⟨x, rfl | hx0, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ((hker x).mpr hx0)
    · rintro (rfl | hy0)
      · exact ⟨ag29Source.refill dir, Or.inl rfl, rfl⟩
      · refine ⟨G29Nonzero.symm y, Or.inr ?_, Equiv.apply_symm_apply _ y⟩
        exact (hker (G29Nonzero.symm y)).mp (by simpa using hy0)
  simp only [ag29Source, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact hpad_of_f3 (c₀ := 1) (c₁ := 0) (Or.inl (by decide))
  · exact hpad_of_f3 (c₀ := 0) (c₁ := 1) (Or.inr (by decide))
  · exact hpad_of_f3 (c₀ := 1) (c₁ := 1) (Or.inl (by decide))
  · exact hpad_of_f3 (c₀ := 1) (c₁ := 2) (Or.inl (by decide))

end AG29PlanarNonExtension

end AffineRigidity
