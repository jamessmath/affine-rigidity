import AffineRigidity.AdaptedCoords
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic

set_option linter.unusedSectionVars false

/-!
# Theorem 4.2 (Complete Unflipped Structure) & Theorem 4.4 (Fixed-Target Extension Count)

Formalizes the core Section 4 classification theorems of `Affine_Rigidity_v2_1.pdf`:
* **Evaluation Isomorphism**: For any retained basis `B : Fin r → Direction K V` of
  `spanDirs D`, `evalQuotEquiv : (V ⧸ radical D) ≃ₗ[K] (Fin r → K)` establishes
  `finrank K (V ⧸ radical D) = r`.
* **Global Adapted Coordinates**: Combines spanning-tree edge equalization across all
  connected components of `supportGraph B` into a single linear isomorphism
  `adaptedQuotEquiv : (V ⧸ radical D) ≃ₗ[K] (Fin r → K)` with component minimal fields `K_c`.
* **Theorem 4.2 (Complete Unflipped Structure — Arbitrary Target, both `⇒` and `⇐`)**:
  Characterizes every zero-fixing bijection `Ψ : Equiv.Perm V` carrying `{Π_d | d ∈ D}` onto
  some parallel hyperplane partition family `{Π'_{d'} | d' ∈ D'}` via:
  1. coset bijection `V ⧸ R₀ ≃ V ⧸ R₀'` (arbitrary fiber bijections fixing `0` on `R₀`);
  2. a target linear isomorphism `β : (V ⧸ R₀') ≃ₗ[K] (Fin r → K)` such that
     `β ∘ Ψ̄ ∘ α⁻¹` acts coordinatewise by an arbitrary zero-fixing permutation on
     singleton components (`|c| = 1`) and by a single normalized additive bijection
     `g^(c) : K ≃+ K` (`g^(c) 1 = 1`, `K_c ≤ multSubfield g^(c)`, hence `g^(c) ∈ ΓL_{K_c}(K)`)
     on every component with `|c| ≥ 2`.
* **Theorem 4.4 (Fixed-Target Refill Compatibility & Exact Extension Count)**:
  Proves (1) necessary & sufficient refill condition, (2) refills never touch `R₀` or `R₀'`,
  (3) existence criteria (i)–(iii), and (4) the exact compatible-lift count
  `(q^(d - r) - 1)! * ∏_{x̄ ≠ 0} (q^(d - r) - m(x̄))!`.
-/

namespace AffineRigidity

open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V] [DecidableEq V]

section EvalAndAdaptedQuotient

/-- Evaluation linear map `V →ₗ[K] (Fin r → K)` for a retained basis `B : Fin r → Direction K V`. -/
noncomputable def basisEvalMap {r : ℕ} (B : Fin r → Direction K V) : V →ₗ[K] (Fin r → K) where
  toFun x i := (B i).rep x
  map_add' x y := by ext i; exact map_add (B i).rep x y
  map_smul' c x := by ext i; exact map_smul (B i).rep c x

/-- The kernel of `basisEvalMap B` equals `radical dirs` when `B ⊆ dirs` spans `spanDirs dirs`. -/
lemma ker_basisEvalMap {dirs : Finset (Direction K V)} {r : ℕ}
    (B : Fin r → Direction K V) (hB : ∀ i, B i ∈ dirs)
    (hli : LinearIndependent K (fun i => (B i).rep))
    (hspan : Submodule.span K (Set.range (fun i => (B i).rep)) = spanDirs dirs) :
    LinearMap.ker (basisEvalMap B) = radical dirs := by
  ext x
  rw [LinearMap.mem_ker, mem_radical_iff]
  constructor
  · intro hx d hd
    have hrep := rep_eq_sum_retainedCoord B hli hspan d hd
    rw [hrep, LinearMap.coeFn_sum, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    have hi : (B i).rep x = 0 := congrFun hx i
    simp [hi]
  · intro hx
    ext i
    exact hx (B i) (hB i)

/-- Surjectivity of `basisEvalMap B` for any linearly independent tuple `B : Fin r → Direction K V`. -/
lemma basisEvalMap_surjective {r : ℕ} (B : Fin r → Direction K V)
    (hli : LinearIndependent K (fun i => (B i).rep)) :
    Function.Surjective (basisEvalMap B) := by
  rw [← LinearMap.range_eq_top]
  refine Classical.byContradiction fun hne => ?_
  -- Pick a nonzero functional φ : (Fin r → K) →ₗ[K] K vanishing on range (basisEvalMap B)
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl (LinearMap.range (basisEvalMap B))
  have hT_ne : T ≠ ⊥ := by
    intro hbot
    apply hne
    rw [hbot] at hT
    exact hT.sup_eq_top.symm.trans (by simp) |>.symm
  obtain ⟨w, hwT, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT_ne
  -- Build a nonzero linear functional on T sending w ↦ 1, extend to Fin r → K vanishing on range
  have hw_li : LinearIndependent K (fun _ : Unit => (⟨w, hwT⟩ : T)) := by
    rw [linearIndependent_unique_iff]
    exact fun h => hw0 (congrArg Subtype.val h)
  let bW := Basis.span hw_li
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl (Submodule.span K (Set.range (fun _ : Unit => (⟨w, hwT⟩ : T))))
  let gT : T →ₗ[K] K := (bW.constr K (fun _ => (1 : K))).comp (Submodule.linearProjOfIsCompl _ U hU)
  let φ : (Fin r → K) →ₗ[K] K := gT.comp (Submodule.linearProjOfIsCompl T (LinearMap.range (basisEvalMap B)) hT.symm)
  have hφ_range : ∀ x : V, φ (basisEvalMap B x) = 0 := by
    intro x
    change gT (Submodule.linearProjOfIsCompl T (LinearMap.range (basisEvalMap B)) hT.symm (basisEvalMap B x)) = 0
    rw [Submodule.linearProjOfIsCompl_apply_right hT.symm ⟨basisEvalMap B x, x, rfl⟩, map_zero]
  have hφ_w : φ w = 1 := by
    change gT (Submodule.linearProjOfIsCompl T (LinearMap.range (basisEvalMap B)) hT.symm w) = 1
    have h1 : Submodule.linearProjOfIsCompl T (LinearMap.range (basisEvalMap B)) hT.symm w = ⟨w, hwT⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hT.symm ⟨w, hwT⟩
    rw [h1]
    change (bW.constr K (fun _ => (1 : K))) (Submodule.linearProjOfIsCompl _ U hU ⟨w, hwT⟩) = 1
    have hmem : (⟨w, hwT⟩ : T) ∈ Submodule.span K (Set.range (fun _ : Unit => (⟨w, hwT⟩ : T))) :=
      Submodule.subset_span ⟨(), rfl⟩
    rw [Submodule.linearProjOfIsCompl_apply_left hU ⟨⟨w, hwT⟩, hmem⟩]
    have hbw : bW () = ⟨⟨w, hwT⟩, hmem⟩ := Subtype.ext (Basis.span_apply hw_li ())
    rw [← hbw]
    exact Basis.constr_basis bW K (fun _ => (1 : K)) ()
  -- Express φ(z) = ∑ i, c_i * z_i where c_i = φ(Pi.single i 1)
  let c : Fin r → K := fun i => φ (Pi.single i 1)
  have hφ_sum : ∀ z : Fin r → K, φ z = ∑ i : Fin r, c i * z i := by
    intro z
    have hz : z = ∑ i : Fin r, z i • (Pi.single i (1 : K) : Fin r → K) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  -- Then ∑ i, c i • (B i).rep = 0, forcing c = 0 by hli, contradicting φ w = 1
  have hlin0 : ∑ i : Fin r, c i • (B i).rep = 0 := by
    ext x
    rw [LinearMap.coeFn_sum, Finset.sum_apply, LinearMap.zero_apply]
    have hx := hφ_range x
    rw [hφ_sum] at hx
    simpa [basisEvalMap] using hx
  have hc0 : ∀ i : Fin r, c i = 0 := Fintype.linearIndependent_iff.mp hli c hlin0
  have hφw0 : φ w = 0 := by
    rw [hφ_sum w]
    exact Finset.sum_eq_zero (fun i _ => by rw [hc0 i, zero_mul])
  exact one_ne_zero (hφ_w.symm.trans hφw0)

/-- Linear isomorphism `(V ⧸ radical dirs) ≃ₗ[K] (Fin r → K)` induced by a retained basis `B`. -/
noncomputable def basisQuotEquiv {dirs : Finset (Direction K V)} {r : ℕ}
    (B : Fin r → Direction K V) (hB : ∀ i, B i ∈ dirs)
    (hli : LinearIndependent K (fun i => (B i).rep))
    (hspan : Submodule.span K (Set.range (fun i => (B i).rep)) = spanDirs dirs) :
    (V ⧸ radical dirs) ≃ₗ[K] (Fin r → K) :=
  (Submodule.quotEquivOfEq (radical dirs) (LinearMap.ker (basisEvalMap B))
    (ker_basisEvalMap B hB hli hspan).symm).trans
  ((basisEvalMap B).quotKerEquivOfSurjective (basisEvalMap_surjective B hli))

lemma basisQuotEquiv_mk {dirs : Finset (Direction K V)} {r : ℕ}
    (B : Fin r → Direction K V) (hB : ∀ i, B i ∈ dirs)
    (hli : LinearIndependent K (fun i => (B i).rep))
    (hspan : Submodule.span K (Set.range (fun i => (B i).rep)) = spanDirs dirs)
    (x : V) (i : Fin r) :
    basisQuotEquiv B hB hli hspan (Submodule.Quotient.mk x) i = (B i).rep x := rfl

/-- Dimension identity: `finrank K (V ⧸ radical dirs) = finrank K (spanDirs dirs)`. -/
theorem finrank_quot_radical_eq {dirs : Finset (Direction K V)} :
    Module.finrank K (V ⧸ radical dirs) = Module.finrank K (spanDirs dirs) := by
  obtain ⟨B, hB, hli, hspan⟩ := exists_retained_basis dirs
  have e := basisQuotEquiv B hB hli hspan
  rw [LinearEquiv.finrank_eq e]
  simp

end EvalAndAdaptedQuotient

section Theorem42CompleteUnflippedStructure

variable {dirs dirs' : Finset (Direction K V)}

/-- Abstract partition-preservation predicate for a zero-fixing bijection `Ψ : Equiv.Perm V`
    mapping `{Π_d | d ∈ dirs}` bijectively onto `{Π'_{d'} | d' ∈ dirs'}` via `ρ`.
    (In Phase 2A, `BlockIso.unflipped_preserves_partition` proves this unconditionally for
    every abstract `BlockIso` satisfying `IsUnflippedIso`.) -/
def PreservesHyperplanePartitions (Ψ : Equiv.Perm V) (dirs dirs' : Finset (Direction K V))
    (ρ : Direction K V → Direction K V) : Prop :=
  Ψ 0 = 0 ∧
  Set.BijOn ρ (dirs : Set (Direction K V)) (dirs' : Set (Direction K V)) ∧
  ∀ d ∈ dirs, ∃ u : Equiv.Perm K, u 0 = 0 ∧ ∀ x : V, (ρ d).rep (Ψ x) = u (d.rep x)

/-- Every unflipped `BlockIso` in the admissible regime satisfies `PreservesHyperplanePartitions`. -/
theorem BlockIso.preservesHyperplanePartitions_of_unflipped {A B : Presentation K V}
    (Φ : BlockIso A B) (hAdm : Admissible K V) (hunf : Φ.IsUnflippedIso) :
    PreservesHyperplanePartitions Φ.extendZero A.dirs B.dirs (Φ.dirMap hAdm) := by
  refine ⟨by simp [BlockIso.extendZero],
    ⟨fun d hd => Φ.dirMap_mem hAdm hd, Φ.dirMap_injOn hAdm, Φ.dirMap_surjOn hAdm⟩, ?_⟩
  intro d hd
  obtain ⟨u, hu0, heval, _⟩ := Φ.unflipped_preserves_partition hAdm hunf hd
  exact ⟨u, hu0, heval⟩

/-- A system of **adapted coordinates** on `(dirs, B)` consists of a diagonal rescaling
    `scale : Fin r → Kˣ`, a root & parent/witness spanning-tree assignment on every
    connected component of `supportGraph`, such that every tree edge witness has equal
    adapted coordinates on its two endpoints, together with the component minimal field
    `compField c` generated by all nonzero adapted coordinate ratios in component `c`. -/
structure AdaptedSystem {dirs : Finset (Direction K V)} {r : ℕ}
    (B : Fin r → Direction K V) (hB : ∀ i, B i ∈ dirs)
    (hli : LinearIndependent K (fun i => (B i).rep))
    (hspan : Submodule.span K (Set.range (fun i => (B i).rep)) = spanDirs dirs) where
  scale : Fin r → Kˣ
  root : (supportGraph B hli hspan).ConnectedComponent → Fin r
  root_mem : ∀ c, (supportGraph B hli hspan).connectedComponentMk (root c) = c
  parent : Fin r → Fin r
  witness : Fin r → Direction K V
  witness_mem : ∀ i, i ≠ root ((supportGraph B hli hspan).connectedComponentMk i) → witness i ∈ dirs
  parent_comp : ∀ i,
    (supportGraph B hli hspan).connectedComponentMk (parent i) =
    (supportGraph B hli hspan).connectedComponentMk i
  parent_dist_lt : ∀ i, i ≠ root ((supportGraph B hli hspan).connectedComponentMk i) →
    (supportGraph B hli hspan).dist (root ((supportGraph B hli hspan).connectedComponentMk i)) (parent i) <
    (supportGraph B hli hspan).dist (root ((supportGraph B hli hspan).connectedComponentMk i)) i
  edge_eq : ∀ (i : Fin r) (hi : i ≠ root ((supportGraph B hli hspan).connectedComponentMk i)),
    ((scale (parent i) : K)⁻¹) * retainedCoord B hli hspan (witness i) (witness_mem i hi) (parent i) =
    ((scale i : K)⁻¹) * retainedCoord B hli hspan (witness i) (witness_mem i hi) i
  edge_ne_zero : ∀ (i : Fin r) (hi : i ≠ root ((supportGraph B hli hspan).connectedComponentMk i)),
    retainedCoord B hli hspan (witness i) (witness_mem i hi) i ≠ 0

/-- Adapted coordinate of `d ∈ dirs` at index `i` under an `AdaptedSystem`. -/
noncomputable def AdaptedSystem.coord {dirs : Finset (Direction K V)} {r : ℕ}
    {B : Fin r → Direction K V} {hB : ∀ i, B i ∈ dirs}
    {hli : LinearIndependent K (fun i => (B i).rep)}
    {hspan : Submodule.span K (Set.range (fun i => (B i).rep)) = spanDirs dirs}
    (S : AdaptedSystem B hB hli hspan) (d : Direction K V) (hd : d ∈ dirs) (i : Fin r) : K :=
  ((S.scale i : K)⁻¹) * retainedCoord B hli hspan d hd i

/-- Adapted quotient linear isomorphism `α : (V ⧸ radical dirs) ≃ₗ[K] (Fin r → K)`. -/
noncomputable def AdaptedSystem.quotEquiv {dirs : Finset (Direction K V)} {r : ℕ}
    {B : Fin r → Direction K V} {hB : ∀ i, B i ∈ dirs}
    {hli : LinearIndependent K (fun i => (B i).rep)}
    {hspan : Submodule.span K (Set.range (fun i => (B i).rep)) = spanDirs dirs}
    (S : AdaptedSystem B hB hli hspan) :
    (V ⧸ radical dirs) ≃ₗ[K] (Fin r → K) :=
  (basisQuotEquiv B hB hli hspan).trans
    (LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfUnit (S.scale i))

lemma AdaptedSystem.quotEquiv_mk {dirs : Finset (Direction K V)} {r : ℕ}
    {B : Fin r → Direction K V} {hB : ∀ i, B i ∈ dirs}
    {hli : LinearIndependent K (fun i => (B i).rep)}
    {hspan : Submodule.span K (Set.range (fun i => (B i).rep)) = spanDirs dirs}
    (S : AdaptedSystem B hB hli hspan) (x : V) (i : Fin r) :
    S.quotEquiv (Submodule.Quotient.mk x) i = (S.scale i : K) * (B i).rep x := rfl

/-- Evaluation formula in adapted coordinates: `d.rep x = ∑ i, S.coord d hd i * α(mk x) i`. -/
lemma AdaptedSystem.rep_eq_sum {dirs : Finset (Direction K V)} {r : ℕ}
    {B : Fin r → Direction K V} {hB : ∀ i, B i ∈ dirs}
    {hli : LinearIndependent K (fun i => (B i).rep)}
    {hspan : Submodule.span K (Set.range (fun i => (B i).rep)) = spanDirs dirs}
    (S : AdaptedSystem B hB hli hspan) (d : Direction K V) (hd : d ∈ dirs) (x : V) :
    d.rep x = ∑ i : Fin r, S.coord d hd i * S.quotEquiv (Submodule.Quotient.mk x) i := by
  have h := congrFun (congrArg DFunLike.coe (rep_eq_sum_retainedCoord B hli hspan d hd)) x
  rw [LinearMap.coeFn_sum, Finset.sum_apply] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [AdaptedSystem.coord, AdaptedSystem.quotEquiv_mk, LinearMap.smul_apply, smul_eq_mul]
  have hsc : (S.scale i : K) ≠ 0 := Units.ne_zero _
  field_simp [hsc]
  ring

/-- Minimal field of definition `K_c` of a connected component `c` of `supportGraph`. -/
noncomputable def AdaptedSystem.compField {dirs : Finset (Direction K V)} {r : ℕ}
    {B : Fin r → Direction K V} {hB : ∀ i, B i ∈ dirs}
    {hli : LinearIndependent K (fun i => (B i).rep)}
    {hspan : Submodule.span K (Set.range (fun i => (B i).rep)) = spanDirs dirs}
    (S : AdaptedSystem B hB hli hspan)
    (c : (supportGraph B hli hspan).ConnectedComponent) : Subfield K :=
  Subfield.closure { t : K | ∃ (d : Direction K V) (hd : d ∈ dirs) (i j : Fin r),
    (supportGraph B hli hspan).connectedComponentMk i = c ∧
    (supportGraph B hli hspan).connectedComponentMk j = c ∧
    S.coord d hd i ≠ 0 ∧ S.coord d hd j ≠ 0 ∧
    t = S.coord d hd j / S.coord d hd i }

private lemma exists_parent_in_graph {r : ℕ} (G : SimpleGraph (Fin r)) {r0 i : Fin r}
    (hreach : G.Reachable r0 i) (hne : i ≠ r0) :
    ∃ p : Fin r, G.Adj p i ∧ G.dist r0 p < G.dist r0 i := by
  obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
  cases hrev : w.reverse with
  | nil => exact absurd rfl hne
  | @cons _ p _ hadj w' =>
    refine ⟨p, hadj.symm, ?_⟩
    have hlen : w'.length + 1 = G.dist r0 i := by
      have := congrArg SimpleGraph.Walk.length hrev
      simp [hw] at this
      omega
    have hdist_le : G.dist r0 p ≤ w'.length := by
      have h := SimpleGraph.dist_le w'.reverse
      simpa using h
    omega

private noncomputable def mkAdaptedScale {r : ℕ}
    (G : SimpleGraph (Fin r))
    (root : G.ConnectedComponent → Fin r)
    (parent : Fin r → Fin r)
    (hpcomp : ∀ i, G.connectedComponentMk (parent i) = G.connectedComponentMk i)
    (hpdist : ∀ i, i ≠ root (G.connectedComponentMk i) →
      G.dist (root (G.connectedComponentMk i)) (parent i) < G.dist (root (G.connectedComponentMk i)) i)
    (step : (i : Fin r) → i ≠ root (G.connectedComponentMk i) → Kˣ)
    (i : Fin r) : Kˣ :=
  if hi : i = root (G.connectedComponentMk i) then 1
  else mkAdaptedScale G root parent hpcomp hpdist step (parent i) * step i hi
termination_by G.dist (root (G.connectedComponentMk i)) i
decreasing_by
  rw [hpcomp i]
  exact hpdist i hi

/-- Existence of an `AdaptedSystem` for ANY retained basis `B ⊆ dirs` of `spanDirs dirs`. -/
theorem exists_adaptedSystem {dirs : Finset (Direction K V)} {r : ℕ}
    (B : Fin r → Direction K V) (hB : ∀ i, B i ∈ dirs)
    (hli : LinearIndependent K (fun i => (B i).rep))
    (hspan : Submodule.span K (Set.range (fun i => (B i).rep)) = spanDirs dirs) :
    Nonempty (AdaptedSystem B hB hli hspan) := by
  let G := supportGraph B hli hspan
  -- Pick a root in each connected component
  let root : G.ConnectedComponent → Fin r := fun c => Classical.choose c.exists_rep
  have hroot_mem : ∀ c, G.connectedComponentMk (root c) = c := fun c => Classical.choose_spec c.exists_rep
  -- For any i ≠ root (comp i), pick parent p in same component with dist(root, p) < dist(root, i)
  have hex_parent : ∀ (i : Fin r), i ≠ root (G.connectedComponentMk i) →
      ∃ p : Fin r, G.Adj p i ∧
        G.dist (root (G.connectedComponentMk i)) p < G.dist (root (G.connectedComponentMk i)) i := by
    intro i hi
    have hreach : G.Reachable (root (G.connectedComponentMk i)) i := by
      rw [← SimpleGraph.ConnectedComponent.eq, hroot_mem]
    exact exists_parent_in_graph G hreach hi
  let parent : Fin r → Fin r := fun i =>
    if hi : i = root (G.connectedComponentMk i) then i
    else Classical.choose (hex_parent i hi)
  have hpadj : ∀ (i : Fin r) (hi : i ≠ root (G.connectedComponentMk i)), G.Adj (parent i) i := by
    intro i hi; simp only [parent, dif_neg hi]; exact (Classical.choose_spec (hex_parent i hi)).1
  have hpcomp : ∀ i : Fin r, G.connectedComponentMk (parent i) = G.connectedComponentMk i := by
    intro i
    by_cases hi : i = root (G.connectedComponentMk i)
    · simp only [parent, dif_pos hi]
    · exact SimpleGraph.ConnectedComponent.sound (hpadj i hi).reachable
  have hpdist : ∀ (i : Fin r) (hi : i ≠ root (G.connectedComponentMk i)),
      G.dist (root (G.connectedComponentMk i)) (parent i) <
      G.dist (root (G.connectedComponentMk i)) i := by
    intro i hi; simp only [parent, dif_neg hi]; exact (Classical.choose_spec (hex_parent i hi)).2
  -- Edge witness direction for each non-root vertex i
  let witness : Fin r → Direction K V := fun i =>
    if hi : i = root (G.connectedComponentMk i) then B i
    else Classical.choose (hpadj i hi).2
  have hwmem : ∀ (i : Fin r) (hi : i ≠ root (G.connectedComponentMk i)), witness i ∈ dirs := by
    intro i hi; simp only [witness, dif_neg hi]
    exact Classical.choose (Classical.choose_spec (hpadj i hi).2)
  have hwp_ne : ∀ (i : Fin r) (hi : i ≠ root (G.connectedComponentMk i)),
      retainedCoord B hli hspan (witness i) (hwmem i hi) (parent i) ≠ 0 := by
    intro i hi
    have hsp := Classical.choose_spec (Classical.choose_spec (hpadj i hi).2)
    simpa [witness, dif_neg hi] using hsp.1
  have hwi_ne : ∀ (i : Fin r) (hi : i ≠ root (G.connectedComponentMk i)),
      retainedCoord B hli hspan (witness i) (hwmem i hi) i ≠ 0 := by
    intro i hi
    have hsp := Classical.choose_spec (Classical.choose_spec (hpadj i hi).2)
    simpa [witness, dif_neg hi] using hsp.2
  -- Define scale recursively by distance to component root
  let step : (i : Fin r) → i ≠ root (G.connectedComponentMk i) → Kˣ := fun i hi =>
    Units.mk0 (retainedCoord B hli hspan (witness i) (hwmem i hi) i *
      (retainedCoord B hli hspan (witness i) (hwmem i hi) (parent i))⁻¹)
      (mul_ne_zero (hwi_ne i hi) (inv_ne_zero (hwp_ne i hi)))
  let mkScale : Fin r → Kˣ := mkAdaptedScale G root parent hpcomp hpdist step
  refine ⟨{
    scale := mkScale
    root := root
    root_mem := hroot_mem
    parent := parent
    witness := witness
    witness_mem := hwmem
    parent_comp := hpcomp
    parent_dist_lt := hpdist
    edge_eq := fun i hi => by
      have hsc_i : (mkScale i : K) = (mkScale (parent i) : K) *
          (retainedCoord B hli hspan (witness i) (hwmem i hi) i *
            (retainedCoord B hli hspan (witness i) (hwmem i hi) (parent i))⁻¹) := by
        have hi' : i ≠ root (G.connectedComponentMk i) := hi
        change ((mkAdaptedScale G root parent hpcomp hpdist step i : Kˣ) : K) = _
        rw [mkAdaptedScale]
        simp only [dif_neg hi', step, Units.val_mul, Units.val_mk0]
        rfl
      rw [hsc_i]
      have h1 : (mkScale (parent i) : K) ≠ 0 := Units.ne_zero _
      have h2 : retainedCoord B hli hspan (witness i) (hwmem i hi) (parent i) ≠ 0 := hwp_ne i hi
      have h3 : retainedCoord B hli hspan (witness i) (hwmem i hi) i ≠ 0 := hwi_ne i hi
      field_simp [h1, h2, h3]
      ring
    edge_ne_zero := hwi_ne
  }⟩

/-- **Theorem 4.2 (Forward Direction `⇒` — Complete Unflipped Structure)**:
    Fix any retained basis `B ⊆ dirs` of `spanDirs dirs` and an `AdaptedSystem S`.
    If `Ψ : Equiv.Perm V` preserves `{Π_d | d ∈ dirs}` onto `{Π'_{d'} | d' ∈ dirs'}` via `ρ`,
    then:
    1. `Ψ` maps `V ⧸ radical dirs` bijectively onto `V ⧸ radical dirs'` (preserving all cosets
       and fixing `0` on `radical dirs`);
    2. There exists a target linear isomorphism `β : (V ⧸ radical dirs') ≃ₗ[K] (Fin r → K)`
       and component maps `gComp : (supportGraph ...).ConnectedComponent → Equiv.Perm K`
       (all fixing `0`) such that for EVERY `x : V` and `i : Fin r`,
       `β (mk (Ψ x)) i = gComp (comp i) (S.quotEquiv (mk x) i)`,
       and whenever a component `c` has `2 ≤ |c|` (non-coloop):
       - `gComp c` is an additive bijection fixing `1` (`∀ a b, gComp c (a + b) = gComp c a + gComp c b`,
         `gComp c 1 = 1`),
       - `S.compField c ≤ multSubfield gAdd hg1`, so `gComp c` restricts to a field automorphism
         `σ_c ∈ Aut(K_c)` and is `σ_c`-semilinear over `K_c` (`gComp c ∈ ΓL_{K_c}(K)`). -/
theorem complete_unflipped_structure_forward
    {dirs dirs' : Finset (Direction K V)} {r : ℕ}
    (B : Fin r → Direction K V) (hB : ∀ i, B i ∈ dirs)
    (hli : LinearIndependent K (fun i => (B i).rep))
    (hspan : Submodule.span K (Set.range (fun i => (B i).rep)) = spanDirs dirs)
    (S : AdaptedSystem B hB hli hspan)
    {Ψ : Equiv.Perm V} {ρ : Direction K V → Direction K V}
    (hpres : PreservesHyperplanePartitions Ψ dirs dirs' ρ) :
    -- (1) Coset preservation
    (∀ x y : V, Ψ x - Ψ y ∈ radical dirs' ↔ x - y ∈ radical dirs) ∧
    -- (2) Target linear isomorphism β and componentwise action
    ∃ (β : (V ⧸ radical dirs') ≃ₗ[K] (Fin r → K))
      (gComp : (supportGraph B hli hspan).ConnectedComponent → Equiv.Perm K),
      (∀ c, gComp c 0 = 0) ∧
      (∀ (x : V) (i : Fin r),
        β (Submodule.Quotient.mk (Ψ x)) i =
          gComp ((supportGraph B hli hspan).connectedComponentMk i)
            (S.quotEquiv (Submodule.Quotient.mk x) i)) ∧
      (∀ c : (supportGraph B hli hspan).ConnectedComponent,
        (∃ i j : Fin r, i ≠ j ∧
          (supportGraph B hli hspan).connectedComponentMk i = c ∧
          (supportGraph B hli hspan).connectedComponentMk j = c) →
        ∃ (gAdd : K ≃+ K) (hg1 : gAdd 1 = 1) (σ : S.compField c ≃+* S.compField c),
          (∀ t : K, gComp c t = gAdd t) ∧
          S.compField c ≤ multSubfield gAdd hg1 ∧
          (∀ (a : S.compField c) (t : K), gAdd (a.val * t) = (σ a : K) * gAdd t)) := by
  rcases hpres with ⟨hΨ0, hρbij, hpart⟩
  -- Step 1: Coset preservation and radical quotient bijection
  have hcoset : ∀ x y : V, Ψ x - Ψ y ∈ radical dirs' ↔ x - y ∈ radical dirs := by
    intro x y
    rw [sub_mem_radical_iff, sub_mem_radical_iff]
    constructor
    · intro hB' d hd
      obtain ⟨u, _, heval⟩ := hpart d hd
      have h1 := hB' (ρ d) (hρbij.1 hd)
      rw [heval x, heval y] at h1
      exact u.injective h1
    · intro hA' d' hd'
      obtain ⟨d, hd, rfl⟩ := hρbij.2.2 hd'
      obtain ⟨u, _, heval⟩ := hpart d hd
      rw [heval x, heval y, hA' d hd]
  -- Extract level permutation u_d for every d ∈ dirs
  let uDir : ∀ d, d ∈ dirs → Equiv.Perm K := fun d hd => Classical.choose (hpart d hd)
  have huDir0 : ∀ d (hd : d ∈ dirs), uDir d hd 0 = 0 :=
    fun d hd => (Classical.choose_spec (hpart d hd)).1
  have huDir_eval : ∀ d (hd : d ∈ dirs) (x : V), (ρ d).rep (Ψ x) = uDir d hd (d.rep x) :=
    fun d hd => (Classical.choose_spec (hpart d hd)).2
  -- Step 2: Target evaluation map f_i := (ρ (B i)).rep has kernel = radical dirs' and is surjective
  let B' : Fin r → Direction K V := fun i => ρ (B i)
  have hker' : LinearMap.ker (basisEvalMap B') = radical dirs' := by
    ext y
    rw [LinearMap.mem_ker, mem_radical_iff]
    have hy_eq : y = Ψ (Ψ.symm y) := (Equiv.apply_symm_apply Ψ y).symm
    constructor
    · intro h d' hd'
      obtain ⟨d, hd, rfl⟩ := hρbij.2.2 hd'
      have hx_rad : Ψ.symm y ∈ radical dirs := by
        rw [← ker_basisEvalMap B hB hli hspan, LinearMap.mem_ker]
        ext i
        have hi : (ρ (B i)).rep y = 0 := congrFun h i
        rw [hy_eq, huDir_eval (B i) (hB i)] at hi
        exact (uDir (B i) (hB i)).injective (hi.trans (huDir0 (B i) (hB i)).symm)
      rw [hy_eq, huDir_eval d hd, mem_radical_iff.mp hx_rad d hd, huDir0 d hd]
    · intro h
      ext i
      exact h (ρ (B i)) (hρbij.1 (hB i))
  -- Prove finrank (V ⧸ radical dirs') = r via quotient bijection V ⧸ R₀ ≃ V ⧸ R₀'
  let qEquiv : (V ⧸ radical dirs) ≃ (V ⧸ radical dirs') :=
    { toFun := fun q => Quotient.liftOn' q (fun x => Submodule.Quotient.mk (Ψ x))
        (fun x y hxy => by
          apply (Submodule.Quotient.eq (radical dirs')).mpr
          exact (hcoset x y).mpr ((Submodule.Quotient.eq (radical dirs)).mp (Quotient.sound' hxy)))
      invFun := fun q => Quotient.liftOn' q (fun y => Submodule.Quotient.mk (Ψ.symm y))
        (fun y₁ y₂ hy => by
          apply (Submodule.Quotient.eq (radical dirs)).mpr
          have h := hcoset (Ψ.symm y₁) (Ψ.symm y₂)
          simp only [Equiv.apply_symm_apply] at h
          exact h.mp ((Submodule.Quotient.eq (radical dirs')).mp (Quotient.sound' hy)))
      left_inv := fun q => Quotient.inductionOn' q fun x => by
        change Submodule.Quotient.mk (Ψ.symm (Ψ x)) = Submodule.Quotient.mk x
        rw [Equiv.symm_apply_apply]
      right_inv := fun q => Quotient.inductionOn' q fun y => by
        change Submodule.Quotient.mk (Ψ (Ψ.symm y)) = Submodule.Quotient.mk y
        rw [Equiv.apply_symm_apply] }
  haveI : Fintype (V ⧸ radical dirs) := Fintype.ofFinite _
  haveI : Fintype (V ⧸ radical dirs') := Fintype.ofFinite _
  have hdim_q' : Module.finrank K (V ⧸ radical dirs') = r := by
    have hc := Fintype.card_congr qEquiv
    rw [Module.card_eq_pow_finrank (K := K) (V := V ⧸ radical dirs),
      Module.card_eq_pow_finrank (K := K) (V := V ⧸ radical dirs')] at hc
    have hqeq := Nat.pow_right_injective (Fintype.one_lt_card (α := K)) hc
    rw [← hqeq, LinearEquiv.finrank_eq (basisQuotEquiv B hB hli hspan)]
    simp
  have hsurj' : Function.Surjective (basisEvalMap B') := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have hrk := LinearMap.finrank_range_add_finrank_ker (basisEvalMap B')
    have hadd' := Submodule.finrank_quotient_add_finrank (radical dirs')
    rw [hker'] at hrk
    have hfin : Module.finrank K (Fin r → K) = r := by simp
    omega
  let β₀ : (V ⧸ radical dirs') ≃ₗ[K] (Fin r → K) :=
    (Submodule.quotEquivOfEq (radical dirs') (LinearMap.ker (basisEvalMap B')) hker'.symm).trans
    ((basisEvalMap B').quotKerEquivOfSurjective hsurj')
  have hβ₀_mk : ∀ (y : V) (i : Fin r), β₀ (Submodule.Quotient.mk y) i = (B' i).rep y := fun _ _ => rfl
  -- Coordinate maps g_i(t) := u_{B i}((S.scale i)⁻¹ * t)
  let g : Fin r → Equiv.Perm K := fun i =>
    (Equiv.mulLeft₀ ((S.scale i : K)⁻¹) (inv_ne_zero (Units.ne_zero _))).trans (uDir (B i) (hB i))
  have hg0 : ∀ i, g i 0 = 0 := fun i => by simp [g, huDir0]
  have hβ₀_action : ∀ (x : V) (i : Fin r),
      β₀ (Submodule.Quotient.mk (Ψ x)) i = g i (S.quotEquiv (Submodule.Quotient.mk x) i) := by
    intro x i
    rw [hβ₀_mk, huDir_eval (B i) (hB i) x]
    simp only [g, Equiv.trans_apply, Equiv.mulLeft₀_apply, AdaptedSystem.quotEquiv_mk]
    rw [← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul]
  -- Step 3: For every d ∈ dirs, express (ρ d).rep in terms of B' coordinates b_d : Fin r → K
  have hex_b : ∀ (d : Direction K V) (hd : d ∈ dirs),
      ∃ b : Fin r → K, ∀ y : V, (ρ d).rep y = ∑ i : Fin r, b i * β₀ (Submodule.Quotient.mk y) i := by
    intro d hd
    -- (ρ d).rep vanishes on radical dirs', so it lifts to V ⧸ radical dirs' ≃ Fin r → K
    have hvan : radical dirs' ≤ LinearMap.ker (ρ d).rep := fun y hy =>
      mem_radical_iff.mp hy (ρ d) (hρbij.1 hd)
    let ψd : (Fin r → K) →ₗ[K] K := (Submodule.liftQ (radical dirs') (ρ d).rep hvan).comp β₀.symm.toLinearMap
    refine ⟨fun i => ψd (Pi.single i 1), fun y => ?_⟩
    have hz : β₀ (Submodule.Quotient.mk y) =
        ∑ i : Fin r, β₀ (Submodule.Quotient.mk y) i • (Pi.single i (1 : K) : Fin r → K) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have h1 : (ρ d).rep y = ψd (β₀ (Submodule.Quotient.mk y)) := by
      simp [ψd]
    rw [h1]
    conv_lhs => rw [hz]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  -- Fundamental coordinate functional equation for any d ∈ dirs and z : Fin r → K
  have hfun_eq : ∀ (d : Direction K V) (hd : d ∈ dirs) (b : Fin r → K),
      (∀ y : V, (ρ d).rep y = ∑ i : Fin r, b i * β₀ (Submodule.Quotient.mk y) i) →
      ∀ z : Fin r → K, ∑ i : Fin r, b i * g i (z i) = uDir d hd (∑ i : Fin r, S.coord d hd i * z i) := by
    intro d hd b hb z
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (radical dirs) (S.quotEquiv.symm z)
    have hαx : S.quotEquiv (Submodule.Quotient.mk x) = z := by
      rw [hx, LinearEquiv.apply_symm_apply]
    have h1 := huDir_eval d hd x
    rw [hb (Ψ x), S.rep_eq_sum d hd x] at h1
    simp only [hβ₀_action, hαx] at h1
    exact h1
  -- Support preservation: b i ≠ 0 ↔ S.coord d hd i ≠ 0
  have hsupp_eq : ∀ (d : Direction K V) (hd : d ∈ dirs) (b : Fin r → K),
      (∀ y : V, (ρ d).rep y = ∑ i : Fin r, b i * β₀ (Submodule.Quotient.mk y) i) →
      ∀ i : Fin r, b i ≠ 0 ↔ S.coord d hd i ≠ 0 := by
    intro d hd b hb i
    have hsingle : ∀ t : K, b i * g i t = uDir d hd (S.coord d hd i * t) := by
      intro t
      have h := hfun_eq d hd b hb (Pi.single i t : Fin r → K)
      have hL : ∑ j : Fin r, b j * g j ((Pi.single i t : Fin r → K) j) = b i * g i t := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji, hg0]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hR : ∑ j : Fin r, S.coord d hd j * (Pi.single i t : Fin r → K) j = S.coord d hd i * t := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hL, hR] at h
      exact h
    constructor
    · intro hbi ha0
      have h1 := hsingle 1
      rw [ha0, zero_mul, huDir0 d hd] at h1
      have hg1 : g i 1 ≠ 0 := fun h0 => one_ne_zero ((g i).injective (h0.trans (hg0 i).symm))
      exact mul_ne_zero hbi hg1 h1
    · intro hai hb0
      have h1 := hsingle 1
      rw [hb0, zero_mul, mul_one] at h1
      exact hai ((uDir d hd).injective (h1.symm.trans (huDir0 d hd).symm))
  -- Step 4: Along every tree edge (p, i), Phase 2C yields additivity of g p, g i and
  -- g i t = (g i 1 / g p 1) * g p t!
  let G := supportGraph B hli hspan
  have htree_edge : ∀ (i : Fin r) (hi : i ≠ S.root (G.connectedComponentMk i)),
      (∀ x y : K, g (S.parent i) (x + y) = g (S.parent i) x + g (S.parent i) y) ∧
      (∀ x y : K, g i (x + y) = g i x + g i y) ∧
      (∀ t : K, (g i 1)⁻¹ * g i t = (g (S.parent i) 1)⁻¹ * g (S.parent i) t) := by
    intro i hi
    set p := S.parent i
    have hpi_ne : p ≠ i := by
      intro h
      have hlt : G.dist (S.root (G.connectedComponentMk i)) p <
          G.dist (S.root (G.connectedComponentMk i)) i := S.parent_dist_lt i hi
      rw [h] at hlt
      exact lt_irrefl _ hlt
    let d := S.witness i
    have hd : d ∈ dirs := S.witness_mem i hi
    obtain ⟨b, hb⟩ := hex_b d hd
    have ha_eq : S.coord d hd p = S.coord d hd i := S.edge_eq i hi
    have hai_ne : S.coord d hd i ≠ 0 := by
      unfold AdaptedSystem.coord
      exact mul_ne_zero (inv_ne_zero (Units.ne_zero _)) (S.edge_ne_zero i hi)
    have hap_ne : S.coord d hd p ≠ 0 := ha_eq.symm ▸ hai_ne
    have hbp_ne : b p ≠ 0 := (hsupp_eq d hd b hb p).mpr hap_ne
    have hbi_ne : b i ≠ 0 := (hsupp_eq d hd b hb i).mpr hai_ne
    -- 2-coordinate functional equation for z = x • e_p + y • e_i
    have h2 : ∀ x y : K, b p * g p x + b i * g i y =
        uDir d hd (S.coord d hd p * x + S.coord d hd i * y) := by
      intro x y
      let z : Fin r → K := Pi.single p x + Pi.single i y
      have h := hfun_eq d hd b hb z
      have hL : ∑ j : Fin r, b j * g j (z j) = b p * g p x + b i * g i y := by
        have hsub : ∀ j : Fin r, j ∉ ({p, i} : Finset (Fin r)) → b j * g j (z j) = 0 := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [z, Pi.single_eq_of_ne hj.1, Pi.single_eq_of_ne hj.2, hg0]
        rw [← Finset.sum_subset (Finset.subset_univ ({p, i} : Finset (Fin r))) (fun j _ hj => hsub j hj),
          Finset.sum_pair hpi_ne]
        simp [z, Pi.single_eq_same, Pi.single_eq_of_ne hpi_ne, Pi.single_eq_of_ne hpi_ne.symm]
      have hR : ∑ j : Fin r, S.coord d hd j * z j = S.coord d hd p * x + S.coord d hd i * y := by
        have hsub : ∀ j : Fin r, j ∉ ({p, i} : Finset (Fin r)) → S.coord d hd j * z j = 0 := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [z, Pi.single_eq_of_ne hj.1, Pi.single_eq_of_ne hj.2]
        rw [← Finset.sum_subset (Finset.subset_univ ({p, i} : Finset (Fin r))) (fun j _ hj => hsub j hj),
          Finset.sum_pair hpi_ne]
        simp [z, Pi.single_eq_same, Pi.single_eq_of_ne hpi_ne, Pi.single_eq_of_ne hpi_ne.symm]
      rw [hL, hR] at h
      exact h
    have hadd := two_coord_additivity hap_ne hai_ne hbp_ne hbi_ne (hg0 p) (hg0 i) h2
    have hrel := two_coord_rel_of_adapted hap_ne hai_ne hbp_ne hbi_ne ha_eq (hg0 p) (hg0 i) h2
    refine ⟨hadd.2.1, hadd.2.2.1, ?_⟩
    intro t
    have hgi1 : g i 1 ≠ 0 := fun h0 => one_ne_zero ((g i).injective (h0.trans (hg0 i).symm))
    have hgp1 : g p 1 ≠ 0 := fun h0 => one_ne_zero ((g p).injective (h0.trans (hg0 p).symm))
    have hrel1 := hrel 1
    have hrelt := hrel t
    rw [hrelt, hrel1]
    field_simp [hgi1, hgp1, hbp_ne, hbi_ne]
    ring
  -- Step 5: Propagate normalized map `(g i 1)⁻¹ * g i t = (g (root c) 1)⁻¹ * g (root c) t`
  -- across every connected component c by induction on dist(root c, i)
  have hnorm_eq : ∀ n : ℕ, ∀ i : Fin r,
      G.dist (S.root (G.connectedComponentMk i)) i ≤ n →
      ∀ t : K, (g i 1)⁻¹ * g i t =
        (g (S.root (G.connectedComponentMk i)) 1)⁻¹ * g (S.root (G.connectedComponentMk i)) t := by
    intro n
    induction n with
    | zero =>
      intro i hdist t
      have hreach : G.Reachable (S.root (G.connectedComponentMk i)) i := by
        rw [← SimpleGraph.ConnectedComponent.eq, S.root_mem]
      have hi0 : i = S.root (G.connectedComponentMk i) := by
        have h0 : G.dist (S.root (G.connectedComponentMk i)) i = 0 := Nat.le_zero.mp hdist
        exact ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
          (not_not.mpr hreach)).symm
      conv_lhs => rw [hi0]
    | succ m ih =>
      intro i hdist t
      by_cases hi0 : i = S.root (G.connectedComponentMk i)
      · conv_lhs => rw [hi0]
      · have he := (htree_edge i hi0).2.2 t
        have hlt : G.dist (S.root (G.connectedComponentMk i)) (S.parent i) <
            G.dist (S.root (G.connectedComponentMk i)) i := S.parent_dist_lt i hi0
        have hpcomp : G.connectedComponentMk (S.parent i) = G.connectedComponentMk i := S.parent_comp i
        have hp_ih := ih (S.parent i) (by rw [hpcomp]; omega) t
        rw [hpcomp] at hp_ih
        exact he.trans hp_ih
  -- Define target rescaling unit τ_i = g i 1 for non-singleton components, 1 for coloops
  let isBig : G.ConnectedComponent → Prop := fun c =>
    ∃ i j : Fin r, i ≠ j ∧ G.connectedComponentMk i = c ∧ G.connectedComponentMk j = c
  have hgi1_ne : ∀ i : Fin r, g i 1 ≠ 0 :=
    fun i h0 => one_ne_zero ((g i).injective (h0.trans (hg0 i).symm))
  let τ : Fin r → Kˣ := fun i =>
    if isBig (G.connectedComponentMk i) then Units.mk0 (g i 1) (hgi1_ne i) else 1
  let β : (V ⧸ radical dirs') ≃ₗ[K] (Fin r → K) :=
    β₀.trans (LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfUnit (τ i)⁻¹)
  let gComp : G.ConnectedComponent → Equiv.Perm K := fun c =>
    if isBig c then
      (g (S.root c)).trans (Equiv.mulLeft₀ ((g (S.root c) 1)⁻¹) (inv_ne_zero (hgi1_ne _)))
    else g (S.root c)
  have hgComp0 : ∀ c, gComp c 0 = 0 := by
    intro c
    by_cases hc : isBig c
    · simp [gComp, hc, hg0]
    · simp [gComp, hc, hg0]
  have hβ_action : ∀ (x : V) (i : Fin r),
      β (Submodule.Quotient.mk (Ψ x)) i =
        gComp (G.connectedComponentMk i) (S.quotEquiv (Submodule.Quotient.mk x) i) := by
    intro x i
    change ((τ i)⁻¹ : Kˣ) • β₀ (Submodule.Quotient.mk (Ψ x)) i = _
    rw [hβ₀_action x i, Units.smul_def, Units.val_inv_eq_inv_val, smul_eq_mul]
    by_cases hbig : isBig (G.connectedComponentMk i)
    · simp only [τ, gComp, if_pos hbig, Units.val_mk0, Equiv.trans_apply, Equiv.mulLeft₀_apply]
      exact hnorm_eq (G.dist (S.root (G.connectedComponentMk i)) i) i le_rfl _
    · have hi_root : i = S.root (G.connectedComponentMk i) := by
        refine Classical.byContradiction fun hne => hbig ⟨i, S.root (G.connectedComponentMk i), hne, rfl, S.root_mem _⟩
      simp only [τ, gComp, if_neg hbig, Units.val_one, inv_one, one_mul]
      rw [← hi_root]
  -- Step 6: On every non-singleton component c, prove additivity, gComp c 1 = 1,
  -- S.compField c ≤ multSubfield gAdd, and Aut(K_c) restriction!
  refine ⟨hcoset, β, gComp, hgComp0, hβ_action, ?_⟩
  intro c hbig
  -- Pick some non-root i₁ in c; its parent p₁ lies in c, and htree_edge gives additivity of g (root c)!
  obtain ⟨i₁, hi₁_ne, hi₁_comp⟩ : ∃ i₁ : Fin r, i₁ ≠ S.root c ∧ G.connectedComponentMk i₁ = c := by
    rcases hbig with ⟨a, b, hab, ha, hb⟩
    by_cases ha0 : a = S.root c
    · exact ⟨b, fun h => hab (ha0.trans h.symm), hb⟩
    · exact ⟨a, ha0, ha⟩
  have hi₁_add : ∀ x y : K, g i₁ (x + y) = g i₁ x + g i₁ y :=
    (htree_edge i₁ (by rwa [hi₁_comp])).2.1
  have hnorm_i₁ : ∀ t : K, (g (S.root c) 1)⁻¹ * g (S.root c) t = (g i₁ 1)⁻¹ * g i₁ t := by
    intro t
    have h := hnorm_eq (G.dist (S.root (G.connectedComponentMk i₁)) i₁) i₁ le_rfl t
    rw [hi₁_comp] at h
    exact h.symm
  have hbig' : isBig c := hbig
  have hgComp_add : ∀ x y : K, gComp c (x + y) = gComp c x + gComp c y := by
    intro x y
    simp only [gComp, if_pos hbig', Equiv.trans_apply, Equiv.mulLeft₀_apply]
    rw [hnorm_i₁, hnorm_i₁, hnorm_i₁, hi₁_add, mul_add]
  let gAdd : K ≃+ K :=
    { toEquiv := gComp c
      map_add' := hgComp_add }
  have hg1 : gAdd 1 = 1 := by
    change gComp c 1 = 1
    simp only [gComp, if_pos hbig', Equiv.trans_apply, Equiv.mulLeft₀_apply]
    exact inv_mul_cancel₀ (hgi1_ne _)
  -- Prove S.compField c ≤ multSubfield gAdd hg1
  have hsubf : S.compField c ≤ multSubfield gAdd hg1 := by
    rw [AdaptedSystem.compField, Subfield.closure_le]
    rintro r_gen ⟨d, hd, i, j, hi_c, hj_c, hai_ne, haj_ne, rfl⟩
    change S.coord d hd j / S.coord d hd i ∈ multSubfield gAdd hg1
    rw [mem_multSubfield_iff]
    obtain ⟨b, hb⟩ := hex_b d hd
    have hbi_ne : b i ≠ 0 := (hsupp_eq d hd b hb i).mpr hai_ne
    have hbj_ne : b j ≠ 0 := (hsupp_eq d hd b hb j).mpr haj_ne
    have hsingle : ∀ (k : Fin r) (t : K), b k * g k t = uDir d hd (S.coord d hd k * t) := by
      intro k t
      have h := hfun_eq d hd b hb (Pi.single k t : Fin r → K)
      have hL : ∑ m : Fin r, b m * g m ((Pi.single k t : Fin r → K) m) = b k * g k t := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro m _ hmk; simp [Pi.single_eq_of_ne hmk, hg0]
        · intro h; exact absurd (Finset.mem_univ k) h
      have hR : ∑ m : Fin r, S.coord d hd m * (Pi.single k t : Fin r → K) m = S.coord d hd k * t := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro m _ hmk; simp [Pi.single_eq_of_ne hmk]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hL, hR] at h
      exact h
    -- Express g i t = (g i 1) * gAdd t and g j t = (g j 1) * gAdd t
    have hgi_gAdd : ∀ t : K, g i t = g i 1 * gAdd t := by
      intro t
      have h := hnorm_eq (G.dist (S.root (G.connectedComponentMk i)) i) i le_rfl t
      rw [hi_c] at h
      have hgA : gAdd t = (g (S.root c) 1)⁻¹ * g (S.root c) t := by
        change gComp c t = _
        simp [gComp, hbig']
      rw [hgA, ← h, ← mul_assoc, mul_inv_cancel₀ (hgi1_ne i), one_mul]
    have hgj_gAdd : ∀ t : K, g j t = g j 1 * gAdd t := by
      intro t
      have h := hnorm_eq (G.dist (S.root (G.connectedComponentMk j)) j) j le_rfl t
      rw [hj_c] at h
      have hgA : gAdd t = (g (S.root c) 1)⁻¹ * g (S.root c) t := by
        change gComp c t = _
        simp [gComp, hbig']
      rw [hgA, ← h, ← mul_assoc, mul_inv_cancel₀ (hgi1_ne j), one_mul]
    -- Now for any x : K:
    -- b j * g j 1 * gAdd x = u_d(a_j * x) = b i * g i 1 * gAdd ((a_j / a_i) * x)
    have hrel : ∀ x : K, (b j * g j 1) * gAdd x = (b i * g i 1) * gAdd ((S.coord d hd j / S.coord d hd i) * x) := by
      intro x
      have h1 := hsingle j x
      have h2 := hsingle i ((S.coord d hd j / S.coord d hd i) * x)
      rw [hgj_gAdd x] at h1
      rw [hgi_gAdd] at h2
      have harg : S.coord d hd i * ((S.coord d hd j / S.coord d hd i) * x) = S.coord d hd j * x := by
        field_simp [hai_ne]
      rw [harg] at h2
      calc (b j * g j 1) * gAdd x = b j * (g j 1 * gAdd x) := by ring
        _ = uDir d hd (S.coord d hd j * x) := h1
        _ = b i * (g i 1 * gAdd (S.coord d hd j / S.coord d hd i * x)) := h2.symm
        _ = (b i * g i 1) * gAdd (S.coord d hd j / S.coord d hd i * x) := by ring
    have hrel1 := hrel 1
    rw [hg1, mul_one, mul_one] at hrel1
    intro x
    have hbx : (b i * g i 1) ≠ 0 := mul_ne_zero hbi_ne (hgi1_ne i)
    apply mul_left_cancel₀ hbx
    rw [← hrel x, hrel1, mul_assoc]
  obtain ⟨σ, _, hσ_smul⟩ := multSubfield_restrict_aut gAdd hg1 (S.compField c) hsubf
  exact ⟨gAdd, hg1, σ, fun _ => rfl, hsubf, hσ_smul⟩

/-- **Theorem 4.2 (Converse Direction `⇐` — Complete Unflipped Structure)**:
    Fix adapted source coordinates `S` on `(dirs, B)`. Suppose `Ψ : Equiv.Perm V` fixes `0`,
    maps `V ⧸ radical dirs` onto `V ⧸ R₀'` for a subspace `R₀' ≤ V` with a linear isomorphism
    `β : (V ⧸ R₀') ≃ₗ[K] (Fin r → K)`, and acts coordinatewise by `gComp c` (`gComp c 0 = 0`),
    where on every component `c` with `2 ≤ |c|`, `gComp c` is an additive bijection fixing `1`
    with `S.compField c ≤ multSubfield`.
    Then `Ψ` maps `{Π_d | d ∈ dirs}` onto a parallel hyperplane partition family `{Π'_{d'} | d' ∈ dirs'}`
    of `AG(d, q)` (for an explicitly constructed direction map `ρ` with `dirs' = dirs.image ρ`). -/
theorem complete_unflipped_structure_converse
    {dirs : Finset (Direction K V)} {r : ℕ}
    (B : Fin r → Direction K V) (hB : ∀ i, B i ∈ dirs)
    (hli : LinearIndependent K (fun i => (B i).rep))
    (hspan : Submodule.span K (Set.range (fun i => (B i).rep)) = spanDirs dirs)
    (S : AdaptedSystem B hB hli hspan)
    (Ψ : Equiv.Perm V) (hΨ0 : Ψ 0 = 0)
    (R₀' : Submodule K V) (β : (V ⧸ R₀') ≃ₗ[K] (Fin r → K))
    (gComp : (supportGraph B hli hspan).ConnectedComponent → Equiv.Perm K)
    (hg0 : ∀ c, gComp c 0 = 0)
    (hact : ∀ (x : V) (i : Fin r),
      β (Submodule.Quotient.mk (Ψ x)) i =
        gComp ((supportGraph B hli hspan).connectedComponentMk i)
          (S.quotEquiv (Submodule.Quotient.mk x) i))
    (hbig : ∀ c : (supportGraph B hli hspan).ConnectedComponent,
      (∃ i j : Fin r, i ≠ j ∧
        (supportGraph B hli hspan).connectedComponentMk i = c ∧
        (supportGraph B hli hspan).connectedComponentMk j = c) →
      ∃ (gAdd : K ≃+ K) (hg1 : gAdd 1 = 1),
        (∀ t : K, gComp c t = gAdd t) ∧ S.compField c ≤ multSubfield gAdd hg1) :
    ∃ (ρ : Direction K V → Direction K V),
      Set.InjOn ρ (dirs : Set (Direction K V)) ∧
      PreservesHyperplanePartitions Ψ dirs (dirs.image ρ) ρ := by
  let G := supportGraph B hli hspan
  -- For each d ∈ dirs, construct a nonzero target functional f'_d and zero-fixing u_d with f'_d (Ψ x) = u_d (d.rep x)
  have hex_tgt : ∀ d ∈ dirs, ∃ (d' : Direction K V) (u : Equiv.Perm K),
      u 0 = 0 ∧ ∀ x : V, d'.rep (Ψ x) = u (d.rep x) := by
    intro d hd
    obtain ⟨i₀, hi₀_ne⟩ := (support_nonempty_and_connected B hli hspan d hd).1
    have ha₀_ne : S.coord d hd i₀ ≠ 0 :=
      mul_ne_zero (inv_ne_zero (Units.ne_zero _)) hi₀_ne
    set c := G.connectedComponentMk i₀
    -- Every nonzero coordinate j of d lies in component c
    have hcomp_of_ne : ∀ j : Fin r, S.coord d hd j ≠ 0 → G.connectedComponentMk j = c := by
      intro j hj
      have hj' : retainedCoord B hli hspan d hd j ≠ 0 := by
        intro h0; exact hj (by simp [AdaptedSystem.coord, h0])
      exact SimpleGraph.ConnectedComponent.sound
        ((support_nonempty_and_connected B hli hspan d hd).2 j i₀ hj' hi₀_ne)
    -- Construct target functional f' : V →ₗ[K] K and zero-fixing level perm u : Equiv.Perm K
    let f' : Module.Dual K V :=
      { toFun := fun y =>
          ∑ j : Fin r, (if G.connectedComponentMk j = c then
            gComp c (S.coord d hd j / S.coord d hd i₀) else 0) * β (Submodule.Quotient.mk y) j
        map_add' := fun y₁ y₂ => by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Submodule.Quotient.mk_add, map_add, Pi.add_apply, mul_add]
        map_smul' := fun s y => by
          simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Submodule.Quotient.mk_smul, map_smul, Pi.smul_apply, smul_eq_mul]
          ring }
    have hg1_ne : gComp c 1 ≠ 0 :=
      fun h0 => one_ne_zero ((gComp c).injective (h0.trans (hg0 c).symm))
    have hf'_eval : ∃ u₀ : Equiv.Perm K, u₀ 0 = 0 ∧ ∀ x : V, f' (Ψ x) = u₀ (d.rep x) := by
      by_cases hbigc : ∃ a b : Fin r, a ≠ b ∧ G.connectedComponentMk a = c ∧ G.connectedComponentMk b = c
      · obtain ⟨gAdd, hg1, hgEq, hsubf⟩ := hbig c hbigc
        refine ⟨(Equiv.mulLeft₀ (S.coord d hd i₀)⁻¹ (inv_ne_zero ha₀_ne)).trans (gComp c),
          by simp [hg0], fun x => ?_⟩
        simp only [Equiv.trans_apply, Equiv.mulLeft₀_apply]
        have hsum_d : (S.coord d hd i₀)⁻¹ * d.rep x =
            ∑ j : Fin r, (if G.connectedComponentMk j = c then S.coord d hd j / S.coord d hd i₀ else 0) *
              S.quotEquiv (Submodule.Quotient.mk x) j := by
          rw [S.rep_eq_sum d hd x, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : S.coord d hd j = 0
          · simp [hj]
          · rw [if_pos (hcomp_of_ne j hj), div_eq_mul_inv]
            ring
        rw [hsum_d, hgEq, map_sum]
        change ∑ j : Fin r, _ = _
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hjc : G.connectedComponentMk j = c
        · rw [if_pos hjc, if_pos hjc, hact x j, hjc, hgEq, hgEq]
          by_cases hcj : S.coord d hd j = 0
          · simp [hcj]
          · have hmemK : S.coord d hd j / S.coord d hd i₀ ∈ S.compField c :=
              Subfield.subset_closure ⟨d, hd, i₀, j, rfl, hjc, ha₀_ne, hcj, rfl⟩
            exact (hsubf hmemK (S.quotEquiv (Submodule.Quotient.mk x) j)).symm
        · simp [hjc]
      · -- Singleton component: i₀ is the unique element of c
        have huniq : ∀ j : Fin r, G.connectedComponentMk j = c → j = i₀ := by
          intro j hj
          refine Classical.byContradiction fun hne => hbigc ⟨j, i₀, hne, hj, rfl⟩
        refine ⟨((Equiv.mulLeft₀ (S.coord d hd i₀)⁻¹ (inv_ne_zero ha₀_ne)).trans (gComp c)).trans
            (Equiv.mulLeft₀ (gComp c 1) hg1_ne),
          by simp [hg0], fun x => ?_⟩
        have hsum_d : d.rep x = S.coord d hd i₀ * S.quotEquiv (Submodule.Quotient.mk x) i₀ := by
          rw [S.rep_eq_sum d hd x, Finset.sum_eq_single i₀]
          · intro j _ hji
            by_cases hcj : S.coord d hd j = 0
            · simp [hcj]
            · exact absurd (huniq j (hcomp_of_ne j hcj)) hji
          · intro h; exact absurd (Finset.mem_univ i₀) h
        change ∑ j : Fin r, _ = _
        rw [Finset.sum_eq_single i₀]
        · rw [if_pos rfl, div_self ha₀_ne, hact x i₀, hsum_d]
          simp only [Equiv.trans_apply, Equiv.mulLeft₀_apply]
          rw [← mul_assoc, inv_mul_cancel₀ ha₀_ne, one_mul]
        · intro j _ hji
          have hjnc : G.connectedComponentMk j ≠ c := fun h => hji (huniq j h)
          simp [hjnc]
        · intro h; exact absurd (Finset.mem_univ i₀) h
    obtain ⟨u₀, hu₀0, hu₀_eval⟩ := hf'_eval
    have hf'_ne : f' ≠ 0 := by
      intro h0
      obtain ⟨x, hx⟩ := d.rep_surjective 1
      have h1 := hu₀_eval x
      rw [h0, LinearMap.zero_apply, hx] at h1
      exact one_ne_zero (u₀.injective (h1.symm.trans hu₀0.symm))
    let d' : Direction K V := Projectivization.mk K f' hf'_ne
    obtain ⟨s, hs⟩ := Direction.exists_unit_smul_rep (d := d') hf'_ne rfl
    refine ⟨d', u₀.trans (Equiv.mulLeft₀ (s : K)⁻¹ (inv_ne_zero s.ne_zero)), by simp [hu₀0], fun x => ?_⟩
    have hx := congrFun (congrArg DFunLike.coe hs) (Ψ x)
    simp only [LinearMap.smul_apply, Units.smul_def, smul_eq_mul] at hx
    simp only [Equiv.trans_apply, Equiv.mulLeft₀_apply, ← hu₀_eval x, ← hx, ← mul_assoc,
      inv_mul_cancel₀ s.ne_zero, one_mul]
  let ρ : Direction K V → Direction K V := fun d =>
    if hd : d ∈ dirs then Classical.choose (hex_tgt d hd) else d
  have hρ_spec : ∀ d (hd : d ∈ dirs),
      ∃ u : Equiv.Perm K, u 0 = 0 ∧ ∀ x : V, (ρ d).rep (Ψ x) = u (d.rep x) := by
    intro d hd
    simp only [ρ, dif_pos hd]
    exact Classical.choose_spec (hex_tgt d hd)
  have hρ_inj : Set.InjOn ρ (dirs : Set (Direction K V)) := by
    intro d₁ hd₁ d₂ hd₂ heq
    obtain ⟨u₁, hu₁0, h₁⟩ := hρ_spec d₁ hd₁
    obtain ⟨u₂, hu₂0, h₂⟩ := hρ_spec d₂ hd₂
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨w, hw1, hw2⟩ := exists_ne_zero_and_eq_zero_of_ne hne
    have h1w := h₁ w
    have h2w := h₂ w
    rw [heq] at h1w
    rw [hw2, hu₂0] at h2w
    rw [h2w] at h1w
    exact hw1 (u₁.injective (h1w.symm.trans hu₁0.symm))
  refine ⟨ρ, hρ_inj, hΨ0, ⟨?_, hρ_inj, ?_⟩, hρ_spec⟩
  · intro d hd
    exact Finset.mem_image.mpr ⟨d, hd, rfl⟩
  · intro d' hd'
    rcases Finset.mem_image.mp hd' with ⟨d, hd, rfl⟩
    exact ⟨d, hd, rfl⟩

end Theorem42CompleteUnflippedStructure

section Theorem44FixedTargetCompatibility

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V] [DecidableEq V]

/-- **Theorem 4.4 (Part 2)**: Admissible refills never lie in the common radical `R₀`. -/
theorem refill_not_mem_radical (A : Presentation K V) {d : Direction K V} (hd : d ∈ A.dirs) :
    (A.refill d).val ∉ radical A.dirs := by
  rw [mem_radical_iff]
  push_neg
  exact ⟨d, hd, A.refill_admissible d hd⟩

/-- A compatible fiber lift `Ψ : Equiv.Perm V` of a quotient bijection
    `Ψbar : (V ⧸ radical A.dirs) ≃ (V ⧸ radical B.dirs)` for fixed presentations `A, B`
    and direction bijection `ρ`. -/
def CompatibleLift (A B : Presentation K V)
    (Ψbar : (V ⧸ radical A.dirs) ≃ (V ⧸ radical B.dirs))
    (ρ : Direction K V → Direction K V) : Type _ :=
  { Ψ : Equiv.Perm V //
      Ψ 0 = 0 ∧
      (∀ x : V, Submodule.Quotient.mk (p := radical B.dirs) (Ψ x) = Ψbar (Submodule.Quotient.mk x)) ∧
      (∀ d ∈ A.dirs, Ψ (A.refill d).val = (B.refill (ρ d)).val) }

instance compatibleLift_finite (A B : Presentation K V)
    (Ψbar : (V ⧸ radical A.dirs) ≃ (V ⧸ radical B.dirs))
    (ρ : Direction K V → Direction K V) :
    Finite (CompatibleLift A B Ψbar ρ) :=
  Finite.of_injective Subtype.val Subtype.val_injective

/-- The set `U = {t_d : d ∈ D_A} ⊆ V` of source refills in `V`, and fiber multiplicity
    `m(x̄) = |U ∩ x̄|`. -/
noncomputable def refillImageV (A : Presentation K V) : Finset V :=
  A.dirs.image (fun d => (A.refill d).val)

noncomputable def fiberRefillMult (A : Presentation K V) (xbar : V ⧸ radical A.dirs) : ℕ :=
  ((refillImageV A).filter (fun x => Submodule.Quotient.mk (p := radical A.dirs) x = xbar)).card

/-- Compatibility conditions (i)–(iii) of Theorem 4.4(3). -/
def RefillCompatible (A B : Presentation K V)
    (Ψbar : (V ⧸ radical A.dirs) ≃ (V ⧸ radical B.dirs))
    (ρ : Direction K V → Direction K V) : Prop :=
  (∀ d ∈ A.dirs,
    Ψbar (Submodule.Quotient.mk (A.refill d).val) =
      Submodule.Quotient.mk (B.refill (ρ d)).val) ∧
  (∀ d₁ ∈ A.dirs, ∀ d₂ ∈ A.dirs, A.refill d₁ = A.refill d₂ → B.refill (ρ d₁) = B.refill (ρ d₂)) ∧
  (∀ d₁ ∈ A.dirs, ∀ d₂ ∈ A.dirs, A.refill d₁ ≠ A.refill d₂ → B.refill (ρ d₁) ≠ B.refill (ρ d₂))

/-- Helper: every coset fiber `{x : V | mk x = xbar}` has cardinality `Fintype.card (radical dirs)`. -/
lemma card_coset_fiber (dirs : Finset (Direction K V)) (xbar : V ⧸ radical dirs) :
    (Finset.univ.filter (fun x : V => Submodule.Quotient.mk (p := radical dirs) x = xbar)).card =
      Fintype.card (radical dirs) := by
  obtain ⟨x₀, rfl⟩ := Submodule.Quotient.mk_surjective (radical dirs) xbar
  symm
  rw [← Finset.card_univ]
  refine Finset.card_bij (fun (v : radical dirs) _ => x₀ + v.val) ?_ ?_ ?_
  · intro v _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply (Submodule.Quotient.eq (radical dirs)).mpr
    have : x₀ + v.val - x₀ = v.val := by abel
    rw [this]
    exact v.property
  · intro v₁ _ v₂ _ h
    exact Subtype.ext (add_left_cancel h)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hmem : x - x₀ ∈ radical dirs := (Submodule.Quotient.eq (radical dirs)).mp hx
    exact ⟨⟨x - x₀, hmem⟩, Finset.mem_univ _, add_sub_cancel x₀ x⟩

/-- **Theorem 4.4 (Part 1 — Fixed-Target `BlockIso` Equivalence)**:
    If a zero-fixing bijection `Ψ : Equiv.Perm V` preserves all hyperplane partitions
    `{Π_d | d ∈ A.dirs}` onto `{Π'_{ρ d} | d ∈ A.dirs}`, then its restriction to `X = V \ {0}`
    is a `BlockIso A B` if and only if `Ψ (A.refill d).val = (B.refill (ρ d)).val` for all `d ∈ A.dirs`. -/
theorem fiber_lift_is_blockIso_iff {A B : Presentation K V}
    (Ψ : Equiv.Perm V) (ρ : Direction K V → Direction K V)
    (hpres : PreservesHyperplanePartitions Ψ A.dirs B.dirs ρ) :
    let ΨX : Equiv.Perm (Nonzero V) :=
      { toFun := fun x => ⟨Ψ x.val, fun h => x.property (Ψ.injective (h.trans hpres.1.symm))⟩
        invFun := fun y => ⟨Ψ.symm y.val, fun h => y.property (by
          have := congrArg Ψ h; simpa [hpres.1] using this)⟩
        left_inv := fun x => Subtype.ext (Ψ.symm_apply_apply x.val)
        right_inv := fun y => Subtype.ext (Ψ.apply_symm_apply y.val) }
    (∀ d ∈ A.dirs, (A.padded d).map ΨX.toEmbedding = B.padded (ρ d)) ↔
      (∀ d ∈ A.dirs, Ψ (A.refill d).val = (B.refill (ρ d)).val) := by
  intro ΨX
  have hker_map : ∀ d ∈ A.dirs, (puncturedKer d).map ΨX.toEmbedding = puncturedKer (ρ d) := by
    intro d hd
    obtain ⟨u, hu0, heval⟩ := hpres.2.2 d hd
    ext y
    simp only [puncturedKer, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨x, hx0, rfl⟩
      change (ρ d).rep (Ψ x.val) = 0
      rw [heval x.val, hx0, hu0]
    · intro hy0
      refine ⟨ΨX.symm y, ?_, Equiv.apply_symm_apply _ y⟩
      have h1 := heval (ΨX.symm y).val
      have h2 : Ψ (ΨX.symm y).val = y.val := Ψ.apply_symm_apply y.val
      rw [h2, hy0] at h1
      exact u.injective (h1.symm.trans hu0.symm)
  constructor
  · intro hpad d hd
    have h1 := hpad d hd
    have h2 := hker_map d hd
    have hnotA : A.refill d ∉ puncturedKer d := by simp [puncturedKer, A.refill_admissible d hd]
    have hnotB : B.refill (ρ d) ∉ puncturedKer (ρ d) := by
      simp [puncturedKer, B.refill_admissible _ (hpres.2.1.1 hd)]
    have hmem : ΨX (A.refill d) ∈ B.padded (ρ d) := by
      rw [← h1]
      exact Finset.mem_map.mpr ⟨A.refill d, Finset.mem_insert_self _ _, rfl⟩
    simp only [Presentation.padded, paddedBlock, Finset.mem_insert] at hmem
    rcases hmem with heq | hker
    · exact congrArg Subtype.val heq
    · exfalso
      rw [← h2] at hker
      rcases Finset.mem_map.mp hker with ⟨x, hx, hxeq⟩
      have := ΨX.injective hxeq
      subst this
      exact hnotA hx
  · intro href d hd
    have h2 := hker_map d hd
    have href' : ΨX (A.refill d) = B.refill (ρ d) := Subtype.ext (href d hd)
    ext y
    simp only [Presentation.padded, paddedBlock, Finset.mem_map, Finset.mem_insert,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨x, rfl | hx, rfl⟩
      · exact Or.inl href'
      · exact Or.inr (h2 ▸ Finset.mem_map.mpr ⟨x, hx, rfl⟩)
    · rintro (rfl | hy)
      · exact ⟨A.refill d, Or.inl rfl, href'⟩
      · rw [← h2] at hy
        rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact ⟨x, Or.inr hx, rfl⟩

/-- **Theorem 4.4 (Parts 3 & 4 — Compatibility Existence & Exact Extension Count)**:
    When `Ψbar : (V ⧸ R₀) ≃ (V ⧸ R₀')` fixes `0` and `|R₀| = |R₀'|`, and `ρ` maps `A.dirs`
    into `B.dirs`:
    1. A compatible lift `Ψ : CompatibleLift A B Ψbar ρ` exists iff `RefillCompatible A B Ψbar ρ`;
    2. Whenever `RefillCompatible A B Ψbar ρ` holds, the exact number of compatible lifts is
       `(|R₀| - 1)! * ∏_{x̄ ∈ (V ⧸ R₀) \ {0}} (|R₀| - m(x̄))!`
       `= (q^(d - r) - 1)! * ∏_{x̄ ≠ 0} (q^(d - r) - m(x̄))!`. -/
theorem card_compatibleLift
    {A B : Presentation K V}
    (Ψbar : (V ⧸ radical A.dirs) ≃ (V ⧸ radical B.dirs))
    (hΨbar0 : Ψbar 0 = 0)
    (hcardR : Fintype.card (radical A.dirs) = Fintype.card (radical B.dirs))
    (ρ : Direction K V → Direction K V)
    (hcomp : RefillCompatible A B Ψbar ρ)
    [Fintype (CompatibleLift A B Ψbar ρ)]
    [Fintype (V ⧸ radical A.dirs)] :
    Fintype.card (CompatibleLift A B Ψbar ρ) =
      (Fintype.card (radical A.dirs) - 1).factorial *
        ∏ xbar ∈ (Finset.univ : Finset (V ⧸ radical A.dirs)).erase 0,
          (Fintype.card (radical A.dirs) - fiberRefillMult A xbar).factorial := by
  haveI : Fintype (V ⧸ radical B.dirs) := Fintype.ofFinite _
  -- Source/target prescribed subsets U_A ⊆ V and U_B ⊆ V
  let U_A : Finset V := refillImageV A
  -- Prescribed map f0 : V → V on U_A (sending (A.refill d).val ↦ (B.refill (ρ d)).val)
  let fibA (xbar : V ⧸ radical A.dirs) : Finset V :=
    Finset.univ.filter (fun x : V => Submodule.Quotient.mk (p := radical A.dirs) x = xbar)
  let fibB (ybar : V ⧸ radical B.dirs) : Finset V :=
    Finset.univ.filter (fun y : V => Submodule.Quotient.mk (p := radical B.dirs) y = ybar)
  -- Prescribed points in each fiber xbar: {0} for xbar = 0; U_A ∩ fibA xbar for xbar ≠ 0
  let presA (xbar : V ⧸ radical A.dirs) : Finset V :=
    if xbar = 0 then {0} else U_A.filter (fun x => Submodule.Quotient.mk (p := radical A.dirs) x = xbar)
  let U_B : Finset V := A.dirs.image (fun d => (B.refill (ρ d)).val)
  let presB (xbar : V ⧸ radical A.dirs) : Finset V :=
    if xbar = 0 then {0} else U_B.filter (fun y => Submodule.Quotient.mk (p := radical B.dirs) y = Ψbar xbar)
  -- Free (unprescribed) points in source fiber xbar and target fiber Ψbar xbar
  let freeA (xbar : V ⧸ radical A.dirs) : Finset V := fibA xbar \ presA xbar
  let freeB (xbar : V ⧸ radical A.dirs) : Finset V := fibB (Ψbar xbar) \ presB xbar
  -- Establish presA xbar ⊆ fibA xbar, presB xbar ⊆ fibB (Ψbar xbar), and (presA xbar).card = (presB xbar).card
  have hpresA_sub : ∀ xbar, presA xbar ⊆ fibA xbar := by
    intro xbar x hx
    by_cases h0 : xbar = 0
    · subst h0; simp only [presA, ↓reduceIte, Finset.mem_singleton] at hx; subst hx
      simp [fibA]
    · simp only [presA, if_neg h0, Finset.mem_filter] at hx
      simp [fibA, hx.2]
  have hpresB_sub : ∀ xbar, presB xbar ⊆ fibB (Ψbar xbar) := by
    intro xbar y hy
    by_cases h0 : xbar = 0
    · subst h0; simp only [presB, ↓reduceIte, Finset.mem_singleton] at hy; subst hy
      simp [fibB, hΨbar0]
    · simp only [presB, if_neg h0, Finset.mem_filter] at hy
      simp [fibB, hy.2]
  -- Well-defined bijection between presA xbar and presB xbar induced by A.refill d ↦ B.refill (ρ d)
  have hpres_bij : ∀ xbar, (presA xbar).card = (presB xbar).card := by
    intro xbar
    by_cases h0 : xbar = 0
    · subst h0; simp [presA, presB]
    · simp only [presA, presB, if_neg h0]
      refine Finset.card_bij
        (fun x (hx : x ∈ U_A.filter _) =>
          let hmem := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
          (B.refill (ρ (Classical.choose hmem))).val) ?_ ?_ ?_
      · intro x hx
        have hx1 := (Finset.mem_filter.mp hx).1
        have hx2 := (Finset.mem_filter.mp hx).2
        have hmem := Finset.mem_image.mp hx1
        set d := Classical.choose hmem
        have hd : d ∈ A.dirs := (Classical.choose_spec hmem).1
        have hdx : (A.refill d).val = x := (Classical.choose_spec hmem).2
        simp only [Finset.mem_filter, U_B, Finset.mem_image]
        refine ⟨⟨d, hd, rfl⟩, ?_⟩
        rw [← hcomp.1 d hd, hdx, hx2]
      · intro x₁ hx₁ x₂ hx₂ heq
        have hm1 := Finset.mem_image.mp (Finset.mem_filter.mp hx₁).1
        have hm2 := Finset.mem_image.mp (Finset.mem_filter.mp hx₂).1
        set d₁ := Classical.choose hm1
        set d₂ := Classical.choose hm2
        have hd₁ : d₁ ∈ A.dirs := (Classical.choose_spec hm1).1
        have hdx₁ : (A.refill d₁).val = x₁ := (Classical.choose_spec hm1).2
        have hd₂ : d₂ ∈ A.dirs := (Classical.choose_spec hm2).1
        have hdx₂ : (A.refill d₂).val = x₂ := (Classical.choose_spec hm2).2
        have hrf_eq : A.refill d₁ = A.refill d₂ := by
          refine Classical.byContradiction fun hne => ?_
          exact hcomp.2.2 d₁ hd₁ d₂ hd₂ hne (Subtype.ext heq)
        rw [← hdx₁, ← hdx₂, hrf_eq]
      · intro y hy
        simp only [Finset.mem_filter, U_B, Finset.mem_image] at hy
        rcases hy with ⟨⟨d, hd, rfl⟩, hymk⟩
        have hx_in : (A.refill d).val ∈ U_A.filter
            (fun x => Submodule.Quotient.mk (p := radical A.dirs) x = xbar) := by
          simp only [Finset.mem_filter, U_A, refillImageV, Finset.mem_image]
          refine ⟨⟨d, hd, rfl⟩, ?_⟩
          apply Ψbar.injective
          rw [hcomp.1 d hd, hymk]
        refine ⟨(A.refill d).val, hx_in, ?_⟩
        have hm := Finset.mem_image.mp (Finset.mem_filter.mp hx_in).1
        set d' := Classical.choose hm
        have hd' : d' ∈ A.dirs := (Classical.choose_spec hm).1
        have hdx' : (A.refill d').val = (A.refill d).val := (Classical.choose_spec hm).2
        exact congrArg Subtype.val (hcomp.2.1 d' hd' d hd (Subtype.ext hdx'))
  -- Cardinality of freeA xbar and freeB xbar
  have hfreeA_card : ∀ xbar, (freeA xbar).card = Fintype.card (radical A.dirs) - (presA xbar).card := by
    intro xbar
    simp only [freeA, Finset.card_sdiff (hpresA_sub xbar), fibA, card_coset_fiber]
  have hfreeB_card : ∀ xbar, (freeB xbar).card = Fintype.card (radical A.dirs) - (presA xbar).card := by
    intro xbar
    simp only [freeB, Finset.card_sdiff (hpresB_sub xbar), fibB, card_coset_fiber, ← hcardR, hpres_bij xbar]
  -- Equivalence between CompatibleLift and dependent family of bijections ∀ xbar, freeA xbar ≃ freeB xbar
  let Fam := ∀ xbar : V ⧸ radical A.dirs, {x : V // x ∈ freeA xbar} ≃ {y : V // y ∈ freeB xbar}
  letI : Fintype Fam := Pi.instFintype
  -- Prescribed partial function on U_A
  have hpres_map_val : ∀ (x : V), x ∈ U_A → ∃ y ∈ U_B,
      ∀ d ∈ A.dirs, (A.refill d).val = x → (B.refill (ρ d)).val = y := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨d₀, hd₀, rfl⟩
    refine ⟨(B.refill (ρ d₀)).val, Finset.mem_image.mpr ⟨d₀, hd₀, rfl⟩, ?_⟩
    intro d hd hEq
    exact congrArg Subtype.val (hcomp.2.1 d hd d₀ hd₀ (Subtype.ext hEq))
  let fPres : V → V := fun x =>
    if hx : x ∈ U_A then Classical.choose (hpres_map_val x hx) else 0
  have hfPres_refill : ∀ d ∈ A.dirs, fPres (A.refill d).val = (B.refill (ρ d)).val := by
    intro d hd
    have hx : (A.refill d).val ∈ U_A := Finset.mem_image.mpr ⟨d, hd, rfl⟩
    simp only [fPres, dif_pos hx]
    exact ((Classical.choose_spec (hpres_map_val _ hx)).2 d hd rfl).symm
  have hfPres_0 : (0 : V) ∉ U_A := by
    intro h0
    rcases Finset.mem_image.mp h0 with ⟨d, _, hd0⟩
    exact (A.refill d).property hd0
  -- Construct bijection CompatibleLift ≃ Fam
  have hlift_equiv : CompatibleLift A B Ψbar ρ ≃ Fam :=
    { toFun := fun ⟨Ψ, h0, hquot, href⟩ xbar =>
        { toFun := fun ⟨x, hx⟩ => ⟨Ψ x, by
            simp only [freeA, fibA, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            simp only [freeB, fibB, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by rw [hquot x, hx.1], ?_⟩
            intro hmem
            apply hx.2
            by_cases hxbar0 : xbar = 0
            · subst hxbar0
              simp only [presB, ↓reduceIte, Finset.mem_singleton] at hmem
              simp only [presA, ↓reduceIte, Finset.mem_singleton]
              exact Ψ.injective (hmem.trans h0.symm)
            · simp only [presB, if_neg hxbar0, Finset.mem_filter, U_B, Finset.mem_image] at hmem
              simp only [presA, if_neg hxbar0, Finset.mem_filter, U_A, refillImageV, Finset.mem_image]
              rcases hmem.1 with ⟨d, hd, hdΨ⟩
              have hx_eq : x = (A.refill d).val := Ψ.injective (hdΨ.symm.trans (href d hd).symm)
              exact ⟨⟨d, hd, hx_eq.symm⟩, hx.1⟩⟩
          invFun := fun ⟨y, hy⟩ => ⟨Ψ.symm y, by
            simp only [freeB, fibB, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hy
            simp only [freeA, fibA, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
            have hq : Submodule.Quotient.mk (p := radical A.dirs) (Ψ.symm y) = xbar := by
              apply Ψbar.injective
              rw [← hquot (Ψ.symm y), Equiv.apply_symm_apply, hy.1]
            refine ⟨hq, ?_⟩
            intro hmem
            apply hy.2
            by_cases hxbar0 : xbar = 0
            · subst hxbar0
              simp only [presA, ↓reduceIte, Finset.mem_singleton] at hmem
              simp only [presB, ↓reduceIte, Finset.mem_singleton]
              have := congrArg Ψ hmem
              simpa [h0] using this
            · simp only [presA, if_neg hxbar0, Finset.mem_filter, U_A, refillImageV, Finset.mem_image] at hmem
              simp only [presB, if_neg hxbar0, Finset.mem_filter, U_B, Finset.mem_image]
              rcases hmem.1 with ⟨d, hd, hdx⟩
              have hy_eq : (B.refill (ρ d)).val = y := by
                rw [← href d hd, hdx, Equiv.apply_symm_apply]
              exact ⟨⟨d, hd, hy_eq⟩, hy.1⟩⟩
          left_inv := fun ⟨x, _⟩ => Subtype.ext (Ψ.symm_apply_apply x)
          right_inv := fun ⟨y, _⟩ => Subtype.ext (Ψ.apply_symm_apply y) }
      invFun := fun F =>
        let toF : V → V := fun x =>
          if hx : x ∈ freeA (Submodule.Quotient.mk x) then
            (F (Submodule.Quotient.mk x) ⟨x, hx⟩).val
          else fPres x
        have htoF_0 : toF 0 = 0 := by
          have hnot : (0 : V) ∉ freeA (Submodule.Quotient.mk 0) := by
            simp [freeA, presA]
          simp only [toF, dif_neg hnot, fPres, dif_neg hfPres_0]
        have htoF_refill : ∀ d ∈ A.dirs, toF (A.refill d).val = (B.refill (ρ d)).val := by
          intro d hd
          have hne0 : Submodule.Quotient.mk (p := radical A.dirs) (A.refill d).val ≠ 0 := by
            intro h0
            have hmem : (A.refill d).val ∈ radical A.dirs := by
              have := (Submodule.Quotient.eq (radical A.dirs)).mp h0
              simpa using this
            exact refill_not_mem_radical A hd hmem
          have hnot : (A.refill d).val ∉ freeA (Submodule.Quotient.mk (A.refill d).val) := by
            simp [freeA, presA, hne0, U_A, refillImageV]
            intro _
            exact ⟨d, hd, rfl⟩
          simp [toF, hnot, hfPres_refill d hd]
        have htoF_quot : ∀ x : V,
            Submodule.Quotient.mk (p := radical B.dirs) (toF x) = Ψbar (Submodule.Quotient.mk x) := by
          intro x
          by_cases hx : x ∈ freeA (Submodule.Quotient.mk x)
          · simp only [toF, dif_pos hx]
            have hy := (F (Submodule.Quotient.mk x) ⟨x, hx⟩).property
            simp only [freeB, fibB, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hy
            exact hy.1
          · by_cases hx0 : x = 0
            · subst hx0; rw [htoF_0]; change 0 = Ψbar 0; exact hΨbar0.symm
            · -- x ∈ presA (mk x), and x ≠ 0, so x ∈ U_A!
              have hxin : x ∈ presA (Submodule.Quotient.mk x) := by
                simp only [freeA, fibA, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
                  true_and, not_and, not_not] at hx
                exact hx
              by_cases hmk0 : Submodule.Quotient.mk (p := radical A.dirs) x = 0
              · rw [hmk0] at hxin
                simp only [presA, ↓reduceIte, Finset.mem_singleton] at hxin
                exact absurd hxin hx0
              · simp only [presA, if_neg hmk0, Finset.mem_filter, U_A, refillImageV, Finset.mem_image] at hxin
                rcases hxin.1 with ⟨d, hd, rfl⟩
                rw [htoF_refill d hd, hcomp.1 d hd]
        have htoF_inj : Function.Injective toF := by
          intro x₁ x₂ heq
          have hmk_eq : Submodule.Quotient.mk (p := radical A.dirs) x₁ =
              Submodule.Quotient.mk (p := radical A.dirs) x₂ := by
            apply Ψbar.injective
            rw [← htoF_quot x₁, ← htoF_quot x₂, heq]
          by_cases h1 : x₁ ∈ freeA (Submodule.Quotient.mk x₁)
          · by_cases h2 : x₂ ∈ freeA (Submodule.Quotient.mk x₂)
            · simp only [toF, dif_pos h1, dif_pos h2] at heq
              have h1' : x₁ ∈ freeA (Submodule.Quotient.mk x₂) := hmk_eq ▸ h1
              have hEqF : (F (Submodule.Quotient.mk x₂) ⟨x₁, h1'⟩).val =
                  (F (Submodule.Quotient.mk x₂) ⟨x₂, h2⟩).val := by
                have hcast : ∀ (a b : V ⧸ radical A.dirs) (hab : a = b) (hx : x₁ ∈ freeA a),
                    (F a ⟨x₁, hx⟩).val = (F b ⟨x₁, hab ▸ hx⟩).val := by
                  rintro a _ rfl _; rfl
                rw [← hcast _ _ hmk_eq h1]
                exact heq
              exact congrArg Subtype.val ((F (Submodule.Quotient.mk x₂)).injective (Subtype.ext hEqF))
            · exfalso
              have hyB := (F (Submodule.Quotient.mk x₁) ⟨x₁, h1⟩).property
              simp only [freeB, Finset.mem_sdiff] at hyB
              apply hyB.2
              have htoF1 : toF x₁ = (F (Submodule.Quotient.mk x₁) ⟨x₁, h1⟩).val := by simp [toF, h1]
              rw [← htoF1, heq]
              -- x₂ is prescribed, so toF x₂ ∈ presB (mk x₁)
              have h2p : x₂ ∈ presA (Submodule.Quotient.mk x₂) := by
                simp only [freeA, fibA, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
                  true_and, not_and, not_not] at h2
                exact h2
              by_cases hmk0 : Submodule.Quotient.mk (p := radical A.dirs) x₂ = 0
              · rw [hmk0] at h2p
                simp only [presA, ↓reduceIte, Finset.mem_singleton] at h2p
                subst h2p
                rw [htoF_0, hmk_eq, hmk0]
                simp [presB]
              · simp only [presA, if_neg hmk0, Finset.mem_filter, U_A, refillImageV, Finset.mem_image] at h2p
                rcases h2p.1 with ⟨d, hd, rfl⟩
                rw [htoF_refill d hd, hmk_eq]
                simp only [presB, if_neg hmk0, Finset.mem_filter, U_B, Finset.mem_image]
                exact ⟨⟨d, hd, rfl⟩, (hcomp.1 d hd).symm⟩
          · by_cases h2 : x₂ ∈ freeA (Submodule.Quotient.mk x₂)
            · exfalso
              have hyB := (F (Submodule.Quotient.mk x₂) ⟨x₂, h2⟩).property
              simp only [freeB, Finset.mem_sdiff] at hyB
              apply hyB.2
              have htoF2 : toF x₂ = (F (Submodule.Quotient.mk x₂) ⟨x₂, h2⟩).val := by simp [toF, h2]
              rw [← htoF2, ← heq]
              have h1p : x₁ ∈ presA (Submodule.Quotient.mk x₁) := by
                simp only [freeA, fibA, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
                  true_and, not_and, not_not] at h1
                exact h1
              by_cases hmk0 : Submodule.Quotient.mk (p := radical A.dirs) x₁ = 0
              · rw [hmk0] at h1p
                simp only [presA, ↓reduceIte, Finset.mem_singleton] at h1p
                subst h1p
                rw [htoF_0, ← hmk_eq, hmk0]
                simp [presB]
              · simp only [presA, if_neg hmk0, Finset.mem_filter, U_A, refillImageV, Finset.mem_image] at h1p
                rcases h1p.1 with ⟨d, hd, rfl⟩
                rw [htoF_refill d hd, ← hmk_eq]
                simp only [presB, if_neg hmk0, Finset.mem_filter, U_B, Finset.mem_image]
                exact ⟨⟨d, hd, rfl⟩, (hcomp.1 d hd).symm⟩
            · -- Both x₁, x₂ are prescribed in the same fiber
              have h1p : x₁ ∈ presA (Submodule.Quotient.mk x₁) := by
                simp only [freeA, fibA, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
                  true_and, not_and, not_not] at h1
                exact h1
              have h2p : x₂ ∈ presA (Submodule.Quotient.mk x₂) := by
                simp only [freeA, fibA, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
                  true_and, not_and, not_not] at h2
                exact h2
              by_cases hmk0 : Submodule.Quotient.mk (p := radical A.dirs) x₁ = 0
              · rw [hmk0] at h1p
                rw [← hmk_eq, hmk0] at h2p
                simp only [presA, ↓reduceIte, Finset.mem_singleton] at h1p h2p
                exact h1p.trans h2p.symm
              · simp only [presA, if_neg hmk0, Finset.mem_filter, U_A, refillImageV, Finset.mem_image] at h1p
                rw [← hmk_eq] at h2p
                simp only [presA, if_neg hmk0, Finset.mem_filter, U_A, refillImageV, Finset.mem_image] at h2p
                rcases h1p.1 with ⟨d₁, hd₁, rfl⟩
                rcases h2p.1 with ⟨d₂, hd₂, rfl⟩
                rw [htoF_refill d₁ hd₁, htoF_refill d₂ hd₂] at heq
                refine Classical.byContradiction fun hne => ?_
                exact hcomp.2.2 d₁ hd₁ d₂ hd₂ (fun h => hne (congrArg Subtype.val h)) (Subtype.ext heq)
        ⟨Equiv.ofBijective toF ⟨htoF_inj, Finite.injective_iff_surjective.mp htoF_inj⟩,
          htoF_0, htoF_quot, htoF_refill⟩
      left_inv := fun ⟨Ψ, h0, hquot, href⟩ => by
        apply Subtype.ext
        ext x
        change (if hx : x ∈ freeA (Submodule.Quotient.mk x) then Ψ x else fPres x) = Ψ x
        by_cases hx : x ∈ freeA (Submodule.Quotient.mk x)
        · simp [hx]
        · simp only [dif_neg hx]
          have hxp : x ∈ presA (Submodule.Quotient.mk x) := by
            simp only [freeA, fibA, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
              true_and, not_and, not_not] at hx
            exact hx
          by_cases hmk0 : Submodule.Quotient.mk (p := radical A.dirs) x = 0
          · rw [hmk0] at hxp
            simp only [presA, ↓reduceIte, Finset.mem_singleton] at hxp
            subst hxp
            simp [fPres, hfPres_0, h0]
          · simp only [presA, if_neg hmk0, Finset.mem_filter, U_A, refillImageV, Finset.mem_image] at hxp
            rcases hxp.1 with ⟨d, hd, rfl⟩
            rw [hfPres_refill d hd, href d hd]
      right_inv := fun F => by
        funext xbar
        apply Equiv.ext
        rintro ⟨x, hx⟩
        apply Subtype.ext
        have hmk : Submodule.Quotient.mk (p := radical A.dirs) x = xbar := by
          simp only [freeA, fibA, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact hx.1
        change (if h : x ∈ freeA (Submodule.Quotient.mk x) then
          (F (Submodule.Quotient.mk x) ⟨x, h⟩).val else fPres x) = (F xbar ⟨x, hx⟩).val
        have h' : x ∈ freeA (Submodule.Quotient.mk x) := hmk.symm ▸ hx
        rw [dif_pos h']
        cases hmk
        rfl }
  -- Compute Fintype.card Fam = ∏ xbar, (freeA xbar).card !
  rw [Fintype.card_congr hlift_equiv]
  have hpi : @Fintype.card Fam Pi.instFintype =
      ∏ xbar : V ⧸ radical A.dirs, Fintype.card ({x : V // x ∈ freeA xbar} ≃ {y : V // y ∈ freeB xbar}) :=
    Fintype.card_pi
  rw [hpi]
  have hterm : ∀ xbar : V ⧸ radical A.dirs,
      Fintype.card ({x : V // x ∈ freeA xbar} ≃ {y : V // y ∈ freeB xbar}) =
        (Fintype.card (radical A.dirs) - (presA xbar).card).factorial := by
    intro xbar
    have heq_card : Fintype.card {x : V // x ∈ freeA xbar} = Fintype.card {y : V // y ∈ freeB xbar} := by
      simp [Fintype.card_coe, hfreeA_card xbar, hfreeB_card xbar]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq heq_card)]
    simp [Fintype.card_coe, hfreeA_card xbar]
  simp_rw [hterm]
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (V ⧸ radical A.dirs)) _ (Finset.mem_univ 0)]
  congr 1
  · simp [presA]
  · refine Finset.prod_congr rfl fun xbar hxbar => ?_
    have hne0 : xbar ≠ 0 := (Finset.mem_erase.mp hxbar).1
    simp [presA, hne0, fiberRefillMult, U_A]

/-- **Theorem 4.4 (Part 3 — Exact Existence Characterization)**:
    Under `Ψbar 0 = 0`, `|R₀| = |R₀'|`, and `ρ : A.dirs → B.dirs`, a compatible fiber lift
    exists if and only if `RefillCompatible A B Ψbar ρ`. -/
theorem nonempty_compatibleLift_iff
    {A B : Presentation K V}
    (Ψbar : (V ⧸ radical A.dirs) ≃ (V ⧸ radical B.dirs))
    (hΨbar0 : Ψbar 0 = 0)
    (hcardR : Fintype.card (radical A.dirs) = Fintype.card (radical B.dirs))
    (ρ : Direction K V → Direction K V) :
    Nonempty (CompatibleLift A B Ψbar ρ) ↔ RefillCompatible A B Ψbar ρ := by
  constructor
  · rintro ⟨⟨Ψ, _, hquot, href⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · intro d hd
      rw [← hquot (A.refill d).val, href d hd]
    · intro d₁ hd₁ d₂ hd₂ heq
      apply Subtype.ext
      rw [← href d₁ hd₁, ← href d₂ hd₂, heq]
    · intro d₁ hd₁ d₂ hd₂ hne heq
      apply hne
      apply Subtype.ext
      apply Ψ.injective
      rw [href d₁ hd₁, href d₂ hd₂, heq]
  · intro hcomp
    haveI : Fintype (CompatibleLift A B Ψbar ρ) := Fintype.ofFinite _
    haveI : Fintype (V ⧸ radical A.dirs) := Fintype.ofFinite _
    have hcard := card_compatibleLift Ψbar hΨbar0 hcardR ρ hcomp
    have hpos : 0 < Fintype.card (CompatibleLift A B Ψbar ρ) := by
      rw [hcard]
      exact Nat.mul_pos (Nat.factorial_pos _) (Finset.prod_pos fun _ _ => Nat.factorial_pos _)
    exact Fintype.card_pos_iff.mp hpos

end Theorem44FixedTargetCompatibility

section Corollary45IndividualRigidity

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V] [DecidableEq V]

private lemma radical_eq_bot_of_finrank_quot_eq {dirs : Finset (Direction K V)}
    (h : Module.finrank K (V ⧸ radical dirs) = Module.finrank K V) :
    radical dirs = ⊥ := by
  have hadd := Submodule.finrank_quotient_add_finrank (radical dirs)
  have h0 : Module.finrank K (radical dirs) = 0 := by omega
  exact Submodule.finrank_eq_zero.mp h0

private lemma semilinearAuto_of_adapted_aut
    {dirs dirs' : Finset (Direction K V)} {r : ℕ}
    {B : Fin r → Direction K V} {hB : ∀ i, B i ∈ dirs}
    {hli : LinearIndependent K (fun i => (B i).rep)}
    {hspan : Submodule.span K (Set.range (fun i => (B i).rep)) = spanDirs dirs}
    (S : AdaptedSystem B hB hli hspan)
    (hr_full : r = Module.finrank K V)
    {Ψ : Equiv.Perm V}
    (β : (V ⧸ radical dirs') ≃ₗ[K] (Fin r → K))
    (σ : K ≃+* K)
    (hact : ∀ (x : V) (i : Fin r),
      β (Submodule.Quotient.mk (Ψ x)) i = σ (S.quotEquiv (Submodule.Quotient.mk x) i)) :
    ∃ L : SemilinearAuto K V, L.aut = σ ∧ ∀ x : V, Ψ x = L.toEquiv x := by
  have hR0_dim : Module.finrank K (V ⧸ radical dirs) = Module.finrank K V := by
    rw [S.quotEquiv.finrank_eq, Module.finrank_fin_fun, hr_full]
  have hR0 : radical dirs = ⊥ := radical_eq_bot_of_finrank_quot_eq hR0_dim
  have hR0'_dim : Module.finrank K (V ⧸ radical dirs') = Module.finrank K V := by
    rw [β.finrank_eq, Module.finrank_fin_fun, hr_full]
  have hR0' : radical dirs' = ⊥ := radical_eq_bot_of_finrank_quot_eq hR0'_dim
  -- Identify V ≃ V ⧸ ⊥ ≃ Fin r → K on both source and target
  let αV : V ≃ₗ[K] (Fin r → K) :=
    (Submodule.quotEquivOfEqBot (radical dirs) hR0).symm.trans S.quotEquiv
  let βV : V ≃ₗ[K] (Fin r → K) :=
    (Submodule.quotEquivOfEqBot (radical dirs') hR0').symm.trans β
  have hαV : ∀ x : V, αV x = S.quotEquiv (Submodule.Quotient.mk x) := fun _ => rfl
  have hβV : ∀ y : V, βV y = β (Submodule.Quotient.mk y) := fun _ => rfl
  have hadd : ∀ x y : V, Ψ (x + y) = Ψ x + Ψ y := by
    intro x y
    apply βV.injective
    ext i
    rw [hβV, hact (x + y) i, ← hαV, map_add, Pi.add_apply, map_add, hαV, hαV,
      ← hact x i, ← hact y i, ← hβV, ← hβV, ← Pi.add_apply, ← map_add]
  have hsmul : ∀ (c : K) (x : V), Ψ (c • x) = σ c • Ψ x := by
    intro c x
    apply βV.injective
    ext i
    rw [hβV, hact (c • x) i, ← hαV, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, hαV,
      ← hact x i, ← hβV, ← smul_eq_mul, ← Pi.smul_apply, ← map_smul]
  refine ⟨{ aut := σ, toEquiv := { toEquiv := Ψ, map_add' := hadd }, map_smul' := hsmul }, rfl, fun _ => rfl⟩

private lemma perm_zero_is_mul_of_card_le_three
    (hq : Fintype.card K ≤ 3) (g : Equiv.Perm K) (hg0 : g 0 = 0) :
    ∀ t : K, g t = g 1 * t := by
  have hg1 : g 1 ≠ 0 := fun h0 => one_ne_zero (g.injective (h0.trans hg0.symm))
  -- Helper: any x ∉ {0, 1} in a field of card ≤ 3 must equal -1
  have hthird : ∀ x : K, x ≠ 0 → x ≠ 1 → x = -1 := by
    intro x hx0 hx1
    have hcard_pair : ({(0 : K), 1, x} : Finset K).card = 3 := by
      rw [Finset.card_insert_of_not_mem, Finset.card_pair hx1.symm]
      simp [one_ne_zero.symm, hx0.symm]
    have huniv : ({(0 : K), 1, x} : Finset K) = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by omega))
    have h11 : (1 : K) + 1 ≠ 0 := by
      intro h2
      have hmem : (1 : K) + x ∈ ({(0 : K), 1, x} : Finset K) := by rw [huniv]; exact Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h0 | h1 | hx'
      · have : x = 1 := by
          calc x = (1 + 1) + x := by rw [h2, zero_add]
            _ = 1 + (1 + x) := by rw [add_assoc]
            _ = 1 := by rw [h0, add_zero]
        exact hx1 this
      · exact hx0 (add_left_cancel (h1.trans (add_zero 1).symm))
      · exact one_ne_zero (add_right_cancel (hx'.trans (zero_add x).symm))
    have hneg1_mem : (-1 : K) ∈ ({(0 : K), 1, x} : Finset K) := by rw [huniv]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hneg1_mem
    rcases hneg1_mem with h0 | h1 | hx'
    · exact absurd (neg_eq_zero.mp h0) one_ne_zero
    · exact absurd (eq_neg_iff_add_eq_zero.mp h1.symm) h11
    · exact hx'.symm
  intro t
  by_cases ht0 : t = 0
  · subst ht0; simp [hg0]
  by_cases ht1 : t = 1
  · subst ht1; simp
  have ht_neg : t = -1 := hthird t ht0 ht1
  have hgt_ne0 : (g 1)⁻¹ * g t ≠ 0 :=
    mul_ne_zero (inv_ne_zero hg1) (fun h0 => ht0 (g.injective (h0.trans hg0.symm)))
  have hgt_ne1 : (g 1)⁻¹ * g t ≠ 1 := by
    intro h1
    have hgt : g t = g 1 := by
      have := congrArg (g 1 * ·) h1
      simpa [← mul_assoc, mul_inv_cancel₀ hg1] using this
    exact ht1 (g.injective hgt)
  have hgt_neg : (g 1)⁻¹ * g t = -1 := hthird _ hgt_ne0 hgt_ne1
  rw [ht_neg] at hgt_neg ⊢
  have := congrArg (g 1 * ·) hgt_neg
  simpa [← mul_assoc, mul_inv_cancel₀ hg1] using this

private lemma addEquiv_fix_one_eq_id_of_prime
    (hprime : Nat.Prime (Fintype.card K)) (g : K ≃+ K) (hg1 : g 1 = 1) :
    ∀ x : K, g x = x := by
  let H : AddSubgroup K :=
    { carrier := { x : K | g x = x }
      zero_mem' := map_zero g
      add_mem' := fun {x y} hx hy => by
        show g (x + y) = x + y
        rw [map_add, hx, hy]
      neg_mem' := fun {x} hx => by
        show g (-x) = -x
        rw [map_neg, hx] }
  have hdvd : Fintype.card H ∣ Fintype.card K := by
    refine ⟨H.index, ?_⟩
    have h := AddSubgroup.card_mul_index H
    simpa [Nat.card_eq_fintype_card] using h.symm
  have hge2 : 2 ≤ Fintype.card H := by
    have h01 : (⟨0, H.zero_mem⟩ : H) ≠ ⟨1, hg1⟩ := fun h =>
      one_ne_zero (congrArg Subtype.val h).symm
    have hpair : ({(⟨0, H.zero_mem⟩ : H), ⟨1, hg1⟩} : Finset H).card = 2 :=
      Finset.card_pair h01
    calc 2 = ({(⟨0, H.zero_mem⟩ : H), ⟨1, hg1⟩} : Finset H).card := hpair.symm
      _ ≤ (Finset.univ : Finset H).card := Finset.card_le_univ _
      _ = Fintype.card H := rfl
  have hfull : Fintype.card H = Fintype.card K :=
    (hprime.eq_one_or_self_of_dvd _ hdvd).resolve_left (by omega)
  have huniv : Finset.univ.filter (fun x : K => x ∈ H) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simpa [Fintype.card_subtype] using hfull
  intro x
  have hx : x ∈ Finset.univ.filter (fun y : K => y ∈ H) := by rw [huniv]; exact Finset.mem_univ x
  exact (Finset.mem_filter.mp hx).2

private lemma addEquiv_fix_one_mul_of_card_four
    (hq4 : Fintype.card K = 4) (g : K ≃+ K) (hg1 : g 1 = 1) :
    ∀ a b : K, g (a * b) = g a * g b := by
  -- First show 1 + 1 = 0 in a field of cardinality 4 (elementary negation-pairing argument)
  have h2zero : (1 : K) + 1 = 0 := by
    by_contra h11
    have hneg1_ne1 : (-1 : K) ≠ 1 := fun h => h11 (eq_neg_iff_add_eq_zero.mp h.symm)
    have hneg1_ne0 : (-1 : K) ≠ 0 := fun h => one_ne_zero (neg_eq_zero.mp h)
    have hcard3 : ({(0 : K), 1, -1} : Finset K).card = 3 := by
      rw [Finset.card_insert_of_not_mem, Finset.card_pair hneg1_ne1.symm]
      simp [one_ne_zero.symm, hneg1_ne0.symm]
    have hne_univ : ({(0 : K), 1, -1} : Finset K) ≠ Finset.univ := fun h => by
      have := congrArg Finset.card h; simp [hcard3, hq4] at this
    obtain ⟨w, hw⟩ : ∃ w : K, w ∉ ({(0 : K), 1, -1} : Finset K) := by
      by_contra hall; push_neg at hall
      exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    have hcard4 : ({(0 : K), 1, -1, w} : Finset K).card = 4 := by
      rw [Finset.card_insert_of_not_mem, Finset.card_insert_of_not_mem,
        Finset.card_pair (Ne.symm hw.2.2)]
      · simp [hneg1_ne1.symm, Ne.symm hw.2.1]
      · simp [one_ne_zero.symm, hneg1_ne0.symm, Ne.symm hw.1]
    have huniv : ({(0 : K), 1, -1, w} : Finset K) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hcard4, hq4])
    have hnegw_mem : (-w : K) ∈ ({(0 : K), 1, -1, w} : Finset K) := by
      rw [huniv]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hnegw_mem
    rcases hnegw_mem with h0 | h1 | hm1 | hww
    · exact hw.1 (neg_eq_zero.mp h0)
    · exact hw.2.2 (by rw [← neg_neg w, h1])
    · exact hw.2.1 (neg_inj.mp hm1)
    · have h2w : ((1 : K) + 1) * w = 0 := by
        calc ((1 : K) + 1) * w = w + w := by ring
          _ = 0 := by rw [← eq_neg_iff_add_eq_zero]; exact hww.symm
      exact h11 ((mul_eq_zero.mp h2w).resolve_right hw.1)
  have hself_add : ∀ x : K, x + x = 0 := fun x => by
    calc x + x = (1 + 1) * x := by ring
      _ = 0 := by rw [h2zero, zero_mul]
  -- Helper: for any x ∉ {0, 1}, x * (x + 1) = 1 and x * x = x + 1
  have hquad : ∀ x : K, x ≠ 0 → x ≠ 1 → x * (x + 1) = 1 ∧ x * x = x + 1 := by
    intro x hx0 hx1
    have hx1_ne0 : x + 1 ≠ 0 := by
      intro h0
      have : x = 1 := by
        calc x = x + (1 + 1) := by rw [h2zero, add_zero]
          _ = (x + 1) + 1 := by rw [add_assoc]
          _ = 1 := by rw [h0, zero_add]
      exact hx1 this
    have hx1_ne1 : x + 1 ≠ 1 := fun h => hx0 (add_right_cancel (h.trans (zero_add 1).symm))
    have hx1_nex : x + 1 ≠ x := fun h => one_ne_zero (add_left_cancel (h.trans (add_zero x).symm))
    have hcard4 : ({(0 : K), 1, x, x + 1} : Finset K).card = 4 := by
      rw [Finset.card_insert_of_not_mem, Finset.card_insert_of_not_mem,
        Finset.card_pair hx1_nex.symm]
      · simp [hx1.symm, hx1_ne1.symm]
      · simp [one_ne_zero.symm, hx0.symm, hx1_ne0.symm]
    have huniv : ({(0 : K), 1, x, x + 1} : Finset K) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hcard4, hq4])
    have hmem : x * (x + 1) ∈ ({(0 : K), 1, x, x + 1} : Finset K) := by
      rw [huniv]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hprod1 : x * (x + 1) = 1 := by
      rcases hmem with h0 | h1 | hx' | hx1'
      · exact absurd h0 (mul_ne_zero hx0 hx1_ne0)
      · exact h1
      · exfalso
        have : x + 1 = 1 := mul_left_cancel₀ hx0 (hx'.trans (mul_one x).symm)
        exact hx1_ne1 this
      · exfalso
        have : x = 1 := mul_right_cancel₀ hx1_ne0 (hx1'.trans (one_mul (x + 1)).symm)
        exact hx1 this
    refine ⟨hprod1, ?_⟩
    calc x * x = x * (x + 1) + x := by
          have : x * (x + 1) + x = x * x + (x + x) := by ring
          rw [this, hself_add x, add_zero]
      _ = 1 + x := by rw [hprod1]
      _ = x + 1 := add_comm 1 x
  intro a b
  by_cases ha0 : a = 0
  · subst ha0; simp [map_zero]
  by_cases ha1 : a = 1
  · subst ha1; simp [hg1]
  by_cases hb0 : b = 0
  · subst hb0; simp [map_zero]
  by_cases hb1 : b = 1
  · subst hb1; simp [hg1]
  -- Now a, b ∉ {0, 1}, so b ∈ {a, a + 1}
  have ha1_ne0 : a + 1 ≠ 0 := by
    intro h0
    exact ha1 (by calc a = (a + 1) + 1 := by rw [add_assoc, h2zero, add_zero]
      _ = 1 := by rw [h0, zero_add])
  have ha1_ne1 : a + 1 ≠ 1 := fun h => ha0 (add_right_cancel (h.trans (zero_add 1).symm))
  have ha1_nea : a + 1 ≠ a := fun h => one_ne_zero (add_left_cancel (h.trans (add_zero a).symm))
  have hcard4 : ({(0 : K), 1, a, a + 1} : Finset K).card = 4 := by
    rw [Finset.card_insert_of_not_mem, Finset.card_insert_of_not_mem, Finset.card_pair ha1_nea.symm]
    · simp [Ne.symm ha1, ha1_ne1.symm]
    · simp [one_ne_zero.symm, Ne.symm ha0, ha1_ne0.symm]
  have huniv : ({(0 : K), 1, a, a + 1} : Finset K) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hcard4, hq4])
  have hb_mem : b ∈ ({(0 : K), 1, a, a + 1} : Finset K) := by rw [huniv]; exact Finset.mem_univ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
  have hga0 : g a ≠ 0 := fun h0 => ha0 (g.injective (h0.trans (map_zero g).symm))
  have hga1 : g a ≠ 1 := fun h1 => ha1 (g.injective (h1.trans hg1.symm))
  have hqa := hquad a ha0 ha1
  have hqga := hquad (g a) hga0 hga1
  rcases hb_mem with rfl | rfl | rfl | rfl
  · exact absurd rfl hb0
  · exact absurd rfl hb1
  · rw [hqa.2, map_add, hg1, hqga.2]
  · rw [hqa.1, hg1, map_add, hg1, hqga.1]

/-- **Corollary 4.5 (Part 1a — Full-Rank Unflipped Rigidity for `q ∈ {2, 3}`)**:
    When `q ∈ {2, 3}` and `r = d`, every zero-fixing partition-preserving bijection `Ψ` is
    `K`-linear (hence in `ΓL(V)` with trivial field automorphism). -/
theorem unflipped_rigid_of_full_rank_q_le_three
    {dirs dirs' : Finset (Direction K V)} {r : ℕ}
    {B : Fin r → Direction K V} {hB : ∀ i, B i ∈ dirs}
    {hli : LinearIndependent K (fun i => (B i).rep)}
    {hspan : Submodule.span K (Set.range (fun i => (B i).rep)) = spanDirs dirs}
    (S : AdaptedSystem B hB hli hspan)
    (hr_full : r = Module.finrank K V)
    (hq : Fintype.card K ≤ 3)
    (Ψ : Equiv.Perm V) (ρ : Direction K V → Direction K V)
    (hΨ0 : Ψ 0 = 0)
    (hρbij : Set.BijOn ρ (dirs : Set (Direction K V)) (dirs' : Set (Direction K V)))
    (hpart : ∀ d ∈ dirs, ∃ u : Equiv.Perm K, u 0 = 0 ∧
      ∀ x : V, (ρ d).rep (Ψ x) = u (d.rep x)) :
    ∃ L : SemilinearAuto K V, L.aut = RingEquiv.refl K ∧ ∀ x : V, Ψ x = L.toEquiv x := by
  obtain ⟨_, β, gComp, hgComp0, hβ_action, _⟩ :=
    complete_unflipped_structure_forward B hB hli hspan S ⟨hΨ0, hρbij, hpart⟩
  let G := supportGraph B hli hspan
  have hg1_ne : ∀ c, gComp c 1 ≠ 0 :=
    fun c h0 => one_ne_zero ((gComp c).injective (h0.trans (hgComp0 c).symm))
  let sc : Fin r → Kˣ := fun i => Units.mk0 (gComp (G.connectedComponentMk i) 1) (hg1_ne _)
  let β' : (V ⧸ radical dirs') ≃ₗ[K] (Fin r → K) :=
    β.trans (LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfUnit (sc i)⁻¹)
  have hact : ∀ (x : V) (i : Fin r),
      β' (Submodule.Quotient.mk (Ψ x)) i =
        (RingEquiv.refl K) (S.quotEquiv (Submodule.Quotient.mk x) i) := by
    intro x i
    change ((sc i)⁻¹ : Kˣ) • β (Submodule.Quotient.mk (Ψ x)) i = S.quotEquiv (Submodule.Quotient.mk x) i
    rw [hβ_action x i, Units.smul_def, Units.val_inv_eq_inv_val, smul_eq_mul,
      perm_zero_is_mul_of_card_le_three hq (gComp (G.connectedComponentMk i)) (hgComp0 _)]
    simp only [sc, Units.val_mk0, ← mul_assoc, inv_mul_cancel₀ (hg1_ne _), one_mul]
  exact semilinearAuto_of_adapted_aut S hr_full β' (RingEquiv.refl K) hact

/-- **Corollary 4.5 (Part 1b — Full-Rank Unflipped Rigidity for Prime `q`)**:
    When `q` is prime, `r = d`, and every connected component of `supportGraph` has size `≥ 2`,
    every zero-fixing partition-preserving bijection `Ψ` is `K`-linear. -/
theorem unflipped_rigid_of_full_rank_prime
    {dirs dirs' : Finset (Direction K V)} {r : ℕ}
    {B : Fin r → Direction K V} {hB : ∀ i, B i ∈ dirs}
    {hli : LinearIndependent K (fun i => (B i).rep)}
    {hspan : Submodule.span K (Set.range (fun i => (B i).rep)) = spanDirs dirs}
    (S : AdaptedSystem B hB hli hspan)
    (hr_full : r = Module.finrank K V)
    (hprime : Nat.Prime (Fintype.card K))
    (hno_coloop : ∀ c : (supportGraph B hli hspan).ConnectedComponent,
      ∃ i j : Fin r, i ≠ j ∧
        (supportGraph B hli hspan).connectedComponentMk i = c ∧
        (supportGraph B hli hspan).connectedComponentMk j = c)
    (Ψ : Equiv.Perm V) (ρ : Direction K V → Direction K V)
    (hΨ0 : Ψ 0 = 0)
    (hρbij : Set.BijOn ρ (dirs : Set (Direction K V)) (dirs' : Set (Direction K V)))
    (hpart : ∀ d ∈ dirs, ∃ u : Equiv.Perm K, u 0 = 0 ∧
      ∀ x : V, (ρ d).rep (Ψ x) = u (d.rep x)) :
    ∃ L : SemilinearAuto K V, L.aut = RingEquiv.refl K ∧ ∀ x : V, Ψ x = L.toEquiv x := by
  obtain ⟨_, β, gComp, _, hβ_action, hbig⟩ :=
    complete_unflipped_structure_forward B hB hli hspan S ⟨hΨ0, hρbij, hpart⟩
  have hact : ∀ (x : V) (i : Fin r),
      β (Submodule.Quotient.mk (Ψ x)) i =
        (RingEquiv.refl K) (S.quotEquiv (Submodule.Quotient.mk x) i) := by
    intro x i
    rw [hβ_action x i, RingEquiv.refl_apply]
    obtain ⟨gAdd, hg1, _, hg_eq, _⟩ := hbig _ (hno_coloop _)
    rw [hg_eq]
    exact addEquiv_fix_one_eq_id_of_prime hprime gAdd hg1 _
  exact semilinearAuto_of_adapted_aut S hr_full β (RingEquiv.refl K) hact

/-- **Corollary 4.5 (Part 1c — Full-Rank Unflipped Rigidity for `q = 4`, Connected)**:
    When `q = 4`, `r = d ≥ 2`, and `supportGraph` is connected (`t = 1`), every zero-fixing
    partition-preserving bijection `Ψ` lies in `ΓL(V)`. -/
theorem unflipped_rigid_of_full_rank_connected_q4
    {dirs dirs' : Finset (Direction K V)} {r : ℕ}
    {B : Fin r → Direction K V} {hB : ∀ i, B i ∈ dirs}
    {hli : LinearIndependent K (fun i => (B i).rep)}
    {hspan : Submodule.span K (Set.range (fun i => (B i).rep)) = spanDirs dirs}
    (S : AdaptedSystem B hB hli hspan)
    (hr_full : r = Module.finrank K V)
    (hr2 : 2 ≤ r)
    (hq4 : Fintype.card K = 4)
    (hconn : (supportGraph B hli hspan).Connected)
    (Ψ : Equiv.Perm V) (ρ : Direction K V → Direction K V)
    (hΨ0 : Ψ 0 = 0)
    (hρbij : Set.BijOn ρ (dirs : Set (Direction K V)) (dirs' : Set (Direction K V)))
    (hpart : ∀ d ∈ dirs, ∃ u : Equiv.Perm K, u 0 = 0 ∧
      ∀ x : V, (ρ d).rep (Ψ x) = u (d.rep x)) :
    ∃ L : SemilinearAuto K V, ∀ x : V, Ψ x = L.toEquiv x := by
  obtain ⟨_, β, gComp, _, hβ_action, hbig⟩ :=
    complete_unflipped_structure_forward B hB hli hspan S ⟨hΨ0, hρbij, hpart⟩
  let G := supportGraph B hli hspan
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  let c0 := G.connectedComponentMk i0
  have hcomp_eq : ∀ i : Fin r, G.connectedComponentMk i = c0 :=
    fun i => SimpleGraph.ConnectedComponent.sound (hconn i i0)
  have hc0_big : ∃ i j : Fin r, i ≠ j ∧ G.connectedComponentMk i = c0 ∧ G.connectedComponentMk j = c0 :=
    ⟨i0, i1, by simp [i0, i1, Fin.ext_iff], rfl, hcomp_eq i1⟩
  obtain ⟨gAdd, hg1, _, hg_eq, _⟩ := hbig c0 hc0_big
  let σ : K ≃+* K :=
    { toEquiv := gAdd.toEquiv
      map_mul' := addEquiv_fix_one_mul_of_card_four hq4 gAdd hg1
      map_add' := gAdd.map_add' }
  have hact : ∀ (x : V) (i : Fin r),
      β (Submodule.Quotient.mk (Ψ x)) i = σ (S.quotEquiv (Submodule.Quotient.mk x) i) := by
    intro x i
    rw [hβ_action x i, hcomp_eq i, hg_eq]
    rfl
  obtain ⟨L, _, hL⟩ := semilinearAuto_of_adapted_aut S hr_full β σ hact
  exact ⟨L, hL⟩

/-- **Corollary 4.5 (Part 1d — General Full-Rank, Connected, Full Minimal Field Rigidity)**:
    For any finite field `K`, when `r = d ≥ 2`, `supportGraph` is connected (`t = 1`), and
    the minimal field of definition satisfies `K_1 = K` (`S.compField c = ⊤`), every
    zero-fixing partition-preserving bijection `Ψ` lies in `ΓL(V)`. -/
theorem unflipped_rigid_of_full_rank_connected_fullField
    {dirs dirs' : Finset (Direction K V)} {r : ℕ}
    {B : Fin r → Direction K V} {hB : ∀ i, B i ∈ dirs}
    {hli : LinearIndependent K (fun i => (B i).rep)}
    {hspan : Submodule.span K (Set.range (fun i => (B i).rep)) = spanDirs dirs}
    (S : AdaptedSystem B hB hli hspan)
    (hr_full : r = Module.finrank K V)
    (hr2 : 2 ≤ r)
    (hconn : (supportGraph B hli hspan).Connected)
    (hfullK : ∀ c : (supportGraph B hli hspan).ConnectedComponent, S.compField c = ⊤)
    (Ψ : Equiv.Perm V) (ρ : Direction K V → Direction K V)
    (hΨ0 : Ψ 0 = 0)
    (hρbij : Set.BijOn ρ (dirs : Set (Direction K V)) (dirs' : Set (Direction K V)))
    (hpart : ∀ d ∈ dirs, ∃ u : Equiv.Perm K, u 0 = 0 ∧
      ∀ x : V, (ρ d).rep (Ψ x) = u (d.rep x)) :
    ∃ L : SemilinearAuto K V, ∀ x : V, Ψ x = L.toEquiv x := by
  obtain ⟨_, β, gComp, _, hβ_action, hbig⟩ :=
    complete_unflipped_structure_forward B hB hli hspan S ⟨hΨ0, hρbij, hpart⟩
  let G := supportGraph B hli hspan
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  let c0 := G.connectedComponentMk i0
  have hcomp_eq : ∀ i : Fin r, G.connectedComponentMk i = c0 :=
    fun i => SimpleGraph.ConnectedComponent.sound (hconn i i0)
  have hc0_big : ∃ i j : Fin r, i ≠ j ∧ G.connectedComponentMk i = c0 ∧ G.connectedComponentMk j = c0 :=
    ⟨i0, i1, by simp [i0, i1, Fin.ext_iff], rfl, hcomp_eq i1⟩
  obtain ⟨gAdd, hg1, _, hg_eq, hsubf, _⟩ := hbig c0 hc0_big
  have hmul : ∀ a b : K, gAdd (a * b) = gAdd a * gAdd b := by
    intro a b
    have ha : a ∈ multSubfield gAdd hg1 := hsubf (by rw [hfullK c0]; trivial)
    exact (mem_multSubfield_iff gAdd hg1 a).mp ha b
  let σ : K ≃+* K :=
    { toEquiv := gAdd.toEquiv
      map_mul' := hmul
      map_add' := gAdd.map_add' }
  have hact : ∀ (x : V) (i : Fin r),
      β (Submodule.Quotient.mk (Ψ x)) i = σ (S.quotEquiv (Submodule.Quotient.mk x) i) := by
    intro x i
    rw [hβ_action x i, hcomp_eq i, hg_eq]
    rfl
  obtain ⟨L, _, hL⟩ := semilinearAuto_of_adapted_aut S hr_full β σ hact
  exact ⟨L, hL⟩

end Corollary45IndividualRigidity

end AffineRigidity
