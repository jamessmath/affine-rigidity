import AffineRigidity.ReviewResolutions

set_option linter.unusedSectionVars false

/-!
# Phase 2 — Corollary 4.5: Worst-Case Rigidity Threshold `B(d, q)` and Regime Inequalities

Formalizes the piecewise density threshold `B(d, q)` from Corollary 4.5(2) of
`Affine_Rigidity_v2_1.pdf` and proves unconditional unflipped rigidity whenever `n > B(d, q)`
across the entire admissible parameter range `(q ≥ 3 ∧ d ≥ 3) ∨ (q = 2 ∧ d ≥ 4)`:

1. `unflippedThreshold (d q : ℕ) : ℕ` (`B(d, q)`):
   * `Nproj q (d - 1)` when `q ≤ 3`;
   * `q + Nat.sqrt q + 1` when `d = 3 ∧ 9 ≤ q ∧ (Nat.sqrt q) ^ 2 = q`;
   * `Nproj q (d - 1) + 1` otherwise.
2. Projective counting and numerical subfield inequalities:
   * `Nproj_mul_sub_one`, `Nproj_succ`, `Nproj_superadd`, `Nproj_sum_components_le`;
   * `card_directions_in_submodule`, `card_dirs_le_Nproj_finrank`;
   * `card_dirs_le_Nproj_subfield`, `Nproj_subfield_le_threshold`.
3. Structural properties derived strictly from `n > B(d, q)`:
   * `finrank_spanDirs_eq_of_gt_threshold` (full rank `r = d`);
   * `supportGraph_connected_of_gt_threshold` (connectedness `t = 1` for `q ≥ 4`);
   * `compField_eq_top_of_gt_threshold` (full component field `K_1 = K` for `q ≥ 5`).
4. `unflipped_rigid_of_card_gt_threshold` (and `unflipped_blockIso_semilinear_of_gt_threshold`):
   derives `∃ L : SemilinearAuto K V` directly from `Admissible K V`, `BlockIso A B`,
   `Φ.IsUnflippedIso`, and `unflippedThreshold d q < A.dirs.card` — with NO extra hypotheses
   on rank, connectedness, or minimal field.
5. Regime separation inequalities:
   `nBound d q 3 ≤ Nproj q (d - 1) ≤ unflippedThreshold d q < nBound d q 2`.
-/

namespace AffineRigidity

open scoped Classical

section NprojArithmetic

/-- Exact divisibility identity `(q - 1) * Nproj q j = q ^ j - 1`. -/
lemma Nproj_mul_sub_one (q j : ℕ) :
    (q - 1) * Nproj q j = q ^ j - 1 := by
  unfold Nproj
  have hdvd : (q - 1) ∣ (q ^ j - 1) := by
    have h := nat_sub_dvd_pow_sub_pow q 1 j
    simpa using h
  exact Nat.mul_div_cancel' hdvd

lemma Nproj_zero (q : ℕ) : Nproj q 0 = 0 := by simp [Nproj]

lemma Nproj_one {q : ℕ} (hq : 2 ≤ q) : Nproj q 1 = 1 := by
  unfold Nproj
  simp [Nat.div_self (show 0 < q - 1 by omega)]

lemma Nproj_two {q : ℕ} (hq : 2 ≤ q) : Nproj q 2 = q + 1 := by
  have hq1 : 0 < q - 1 := by omega
  apply Nat.eq_of_mul_eq_mul_left hq1
  rw [Nproj_mul_sub_one q 2]
  have h1 : (q - 1) * (q + 1) + 1 = q ^ 2 := by
    zify [show 1 ≤ q by omega]; ring
  omega

lemma Nproj_three {q : ℕ} (hq : 2 ≤ q) : Nproj q 3 = q ^ 2 + q + 1 := by
  have hq1 : 0 < q - 1 := by omega
  apply Nat.eq_of_mul_eq_mul_left hq1
  rw [Nproj_mul_sub_one q 3]
  have h1 : (q - 1) * (q ^ 2 + q + 1) + 1 = q ^ 3 := by
    zify [show 1 ≤ q by omega]; ring
  omega

lemma Nproj_succ_eq {q : ℕ} (hq : 2 ≤ q) (j : ℕ) :
    Nproj q (j + 1) = q ^ j + Nproj q j := by
  have hq1 : 0 < q - 1 := by omega
  apply Nat.eq_of_mul_eq_mul_left hq1
  rw [Nproj_mul_sub_one q (j + 1), mul_add, Nproj_mul_sub_one q j]
  have hpow : 1 ≤ q ^ j := Nat.one_le_pow j q (by omega)
  have hpow' : 1 ≤ q ^ (j + 1) := Nat.one_le_pow (j + 1) q (by omega)
  zify [show 1 ≤ q by omega, hpow, hpow']
  ring

lemma Nproj_mono {q : ℕ} (hq : 2 ≤ q) {a b : ℕ} (hab : a ≤ b) :
    Nproj q a ≤ Nproj q b := by
  have hq1 : 0 < q - 1 := by omega
  refine Nat.le_of_mul_le_mul_left ?_ hq1
  rw [Nproj_mul_sub_one q a, Nproj_mul_sub_one q b]
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hab) 1

lemma Nproj_lt_two_mul_pow {q : ℕ} (hq : 2 ≤ q) {d : ℕ} (hd : 1 ≤ d) :
    Nproj q d < 2 * q ^ (d - 1) := by
  have hq1 : 0 < q - 1 := by omega
  refine Nat.lt_of_mul_lt_mul_left (a := q - 1) ?_
  rw [Nproj_mul_sub_one q d]
  have hpow : q ^ d = q * q ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
  have h2 : q ≤ (q - 1) * 2 := by omega
  have hpos : 1 ≤ q ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
  have hmul : q * q ^ (d - 1) ≤ (q - 1) * (2 * q ^ (d - 1)) := by
    calc q * q ^ (d - 1) ≤ ((q - 1) * 2) * q ^ (d - 1) := Nat.mul_le_mul_right _ h2
      _ = (q - 1) * (2 * q ^ (d - 1)) := by ring
  have hpow_pos : 1 ≤ q ^ d := Nat.one_le_pow _ _ (by omega)
  omega

/-- Superadditivity of `Nproj`: for `a, b ≥ 1` and `q ≥ 2`,
    `Nproj q a + Nproj q b ≤ Nproj q (a + b - 1) + 1`. -/
lemma Nproj_superadd {q : ℕ} (hq : 2 ≤ q) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Nproj q a + Nproj q b ≤ Nproj q (a + b - 1) + 1 := by
  have hq1 : 0 < q - 1 := by omega
  refine Nat.le_of_mul_le_mul_left ?_ hq1
  rw [mul_add, mul_add, Nproj_mul_sub_one q a, Nproj_mul_sub_one q b,
    Nproj_mul_sub_one q (a + b - 1), mul_one]
  have hpa : 1 ≤ q ^ a := Nat.one_le_pow _ _ (by omega)
  have hpb : 1 ≤ q ^ b := Nat.one_le_pow _ _ (by omega)
  have hpab : 1 ≤ q ^ (a + b - 1) := Nat.one_le_pow _ _ (by omega)
  have hpa' : 1 ≤ q ^ (a - 1) := Nat.one_le_pow _ _ (by omega)
  have hpb' : 1 ≤ q ^ (b - 1) := Nat.one_le_pow _ _ (by omega)
  have ha_eq : q ^ a = q * q ^ (a - 1) := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ, mul_comm]
  have hb_eq : q ^ b = q * q ^ (b - 1) := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ, mul_comm]
  have hab_eq : q ^ (a + b - 1) = q * (q ^ (a - 1) * q ^ (b - 1)) := by
    rw [← pow_add, show (a - 1) + (b - 1) = (a + b - 1) - 1 by omega]
    conv_lhs => rw [show a + b - 1 = (a + b - 1 - 1) + 1 by omega, pow_succ, mul_comm]
  have hineq : q ^ a + q ^ b ≤ q ^ (a + b - 1) + q := by
    rw [ha_eq, hb_eq, hab_eq]
    have hpaZ : (1 : ℤ) ≤ (q ^ (a - 1) : ℤ) := by exact_mod_cast hpa'
    have hpbZ : (1 : ℤ) ≤ (q ^ (b - 1) : ℤ) := by exact_mod_cast hpb'
    have hqZ : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
    have hnonneg : (0 : ℤ) ≤ ((q ^ (a - 1) : ℤ) - 1) * ((q ^ (b - 1) : ℤ) - 1) :=
      mul_nonneg (by linarith) (by linarith)
    zify
    nlinarith
  omega

/-- Component-sum superadditivity: if a finite index set `s` with `s.card ≥ 2` assigns positive
    integers `f c ≥ 1` with total sum `∑ c ∈ s, f c = d`, then
    `∑ c ∈ s, Nproj q (f c) ≤ Nproj q (d - 1) + 1`. -/
lemma Nproj_sum_components_le {ι : Type*} [DecidableEq ι] {q : ℕ} (hq : 2 ≤ q)
    (s : Finset ι) (hs : 2 ≤ s.card) (f : ι → ℕ) (hpos : ∀ c ∈ s, 1 ≤ f c) :
    ∑ c ∈ s, Nproj q (f c) ≤ Nproj q ((∑ c ∈ s, f c) - 1) + 1 := by
  -- Prove a slightly stronger statement by induction on s.card ≥ 2:
  -- For any nonempty s, ∑ c ∈ s, Nproj q (f c) ≤ Nproj q (∑ c ∈ s, f c)
  have h1 : ∀ t : Finset ι, (∀ c ∈ t, 1 ≤ f c) → ∑ c ∈ t, Nproj q (f c) ≤ Nproj q (∑ c ∈ t, f c) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp [Nproj_zero]
    | @insert a t' ha ih =>
      intro hpt
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      by_cases ht' : t' = ∅
      · subst ht'; simp
      · have hne : t'.Nonempty := Finset.nonempty_iff_ne_empty.mpr ht'
        have hsum_pos : 1 ≤ ∑ c ∈ t', f c := by
          obtain ⟨b, hb⟩ := hne
          calc 1 ≤ f b := hpt b (Finset.mem_insert_of_mem hb)
            _ ≤ ∑ c ∈ t', f c := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb
        have hfa : 1 ≤ f a := hpt a (Finset.mem_insert_self _ _)
        have hih := ih (fun c hc => hpt c (Finset.mem_insert_of_mem hc))
        calc Nproj q (f a) + ∑ c ∈ t', Nproj q (f c)
            ≤ Nproj q (f a) + Nproj q (∑ c ∈ t', f c) := Nat.add_le_add_left hih _
          _ ≤ Nproj q (f a + (∑ c ∈ t', f c) - 1) + 1 := Nproj_superadd hq hfa hsum_pos
          _ ≤ Nproj q (f a + ∑ c ∈ t', f c) := by
              have hEq : f a + ∑ c ∈ t', f c = (f a + ∑ c ∈ t', f c - 1) + 1 := by omega
              conv_rhs => rw [hEq, Nproj_succ_eq hq]
              have hge1 : 1 ≤ q ^ (f a + ∑ c ∈ t', f c - 1) := Nat.one_le_pow _ _ (by omega)
              omega
  -- Split off one element a ∈ s; the remaining s.erase a is nonempty (since s.card ≥ 2)!
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  let t := s.erase a
  have ht_nonempty : t.Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ha]
    omega
  have hsum_t : 1 ≤ ∑ c ∈ t, f c := by
    obtain ⟨b, hb⟩ := ht_nonempty
    calc 1 ≤ f b := hpos b (Finset.mem_of_mem_erase hb)
      _ ≤ ∑ c ∈ t, f c := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb
  have hfa : 1 ≤ f a := hpos a ha
  rw [← Finset.add_sum_erase s _ ha, ← Finset.add_sum_erase s f ha]
  calc Nproj q (f a) + ∑ c ∈ t, Nproj q (f c)
      ≤ Nproj q (f a) + Nproj q (∑ c ∈ t, f c) :=
        Nat.add_le_add_left (h1 t (fun c hc => hpos c (Finset.mem_of_mem_erase hc))) _
    _ ≤ Nproj q (f a + (∑ c ∈ t, f c) - 1) + 1 := Nproj_superadd hq hfa hsum_t

end NprojArithmetic

section UnflippedThresholdDef

/-- **Corollary 4.5(2) — Piecewise Unflipped Rigidity Threshold `B(d, q)`**:
    * `N_{d-1}(q)` when `q ∈ {2, 3}`;
    * `q + √q + 1` when `d = 3` and `q = s^2 ≥ 9` is a square (`s ≥ 3`);
    * `N_{d-1}(q) + 1` otherwise. -/
def unflippedThreshold (d q : ℕ) : ℕ :=
  if q ≤ 3 then Nproj q (d - 1)
  else if d = 3 ∧ 9 ≤ q ∧ (Nat.sqrt q) ^ 2 = q then q + Nat.sqrt q + 1
  else Nproj q (d - 1) + 1

/-- Regime inequality 1: `n_3(d, q) ≤ N_{d-1}(q)` for all `d ≥ 3, q ≥ 2`. -/
theorem nBound_three_le_Nproj_pred {d q : ℕ} (hq : 2 ≤ q) (hd : 3 ≤ d) :
    nBound d q 3 ≤ Nproj q (d - 1) := by
  unfold nBound
  have h1 : Nproj q (d - 1) = q ^ (d - 2) + q ^ (d - 3) + Nproj q (d - 3) := by
    rw [show d - 1 = (d - 2) + 1 by omega, Nproj_succ_eq hq,
      show d - 2 = (d - 3) + 1 by omega, Nproj_succ_eq hq, add_assoc]
  have h2 : q ^ (d - 2) = q * q ^ (d - 3) := by
    rw [show d - 2 = (d - 3) + 1 by omega, pow_succ, mul_comm]
  rw [h1, h2]
  have hle : 3 * q ^ (d - 3) ≤ q * q ^ (d - 3) + q ^ (d - 3) := by
    have : 3 ≤ q + 1 := by omega
    calc 3 * q ^ (d - 3) ≤ (q + 1) * q ^ (d - 3) := Nat.mul_le_mul_right _ this
      _ = q * q ^ (d - 3) + q ^ (d - 3) := by ring
  omega

/-- Regime inequality 2: `N_{d-1}(q) ≤ B(d, q)` for all `d ≥ 3, q ≥ 2`. -/
theorem Nproj_pred_le_unflippedThreshold {d q : ℕ} (hq : 2 ≤ q) (hd : 3 ≤ d) :
    Nproj q (d - 1) ≤ unflippedThreshold d q := by
  unfold unflippedThreshold
  split_ifs with h1 h2
  · exact le_rfl
  · rcases h2 with ⟨rfl, hq9, hsq⟩
    rw [show 3 - 1 = 2 by rfl, Nproj_two hq]
    have hs3 : 3 ≤ Nat.sqrt q := by
      have : 3 ^ 2 ≤ q := by omega
      exact Nat.le_sqrt.mpr (by omega)
    omega
  · omega

/-- For `q ≥ 4` and `d ≥ 3`, `N_{d-1}(q) + 1 ≤ B(d, q)`. -/
theorem Nproj_pred_add_one_le_unflippedThreshold {d q : ℕ} (hq : 4 ≤ q) (hd : 3 ≤ d) :
    Nproj q (d - 1) + 1 ≤ unflippedThreshold d q := by
  unfold unflippedThreshold
  rw [if_neg (by omega : ¬ q ≤ 3)]
  split_ifs with h2
  · rcases h2 with ⟨rfl, hq9, hsq⟩
    rw [show 3 - 1 = 2 by rfl, Nproj_two (by omega)]
    have hs3 : 3 ≤ Nat.sqrt q := Nat.le_sqrt.mpr (by omega)
    omega
  · exact le_rfl

/-- Regime inequality 3: `B(d, q) < n_2(d, q)` across the entire admissible regime
    (`(q ≥ 3 ∧ d ≥ 3) ∨ (q = 2 ∧ d ≥ 4)`). -/
theorem unflippedThreshold_lt_nBound_two {d q : ℕ}
    (hAdm : (3 ≤ q ∧ 3 ≤ d) ∨ (q = 2 ∧ 4 ≤ d)) :
    unflippedThreshold d q < nBound d q 2 := by
  have hq : 2 ≤ q := by rcases hAdm with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hd : 3 ≤ d := by rcases hAdm with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hn2 : nBound d q 2 = q ^ (d - 2) + Nproj q (d - 1) := by
    unfold nBound
    rw [show d - 1 = (d - 2) + 1 by omega, Nproj_succ_eq hq]
    ring
  rw [hn2]
  unfold unflippedThreshold
  split_ifs with h1 h2
  · have hpos : 0 < q ^ (d - 2) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
    omega
  · rcases h2 with ⟨rfl, hq9, hsq⟩
    rw [show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, pow_one, Nproj_two hq]
    have hs3 : 3 ≤ Nat.sqrt q := Nat.le_sqrt.mpr (by omega)
    have hlt : Nat.sqrt q < q := by nlinarith
    omega
  · have hq4 : 4 ≤ q := by omega
    have hge4 : 4 ≤ q ^ (d - 2) := by
      calc 4 ≤ q := hq4
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ (d - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- Combined regime separation chain from Theorem 5.1:
    `n_3(d, q) ≤ N_{d-1}(q) ≤ B(d, q) < n_2(d, q)`. -/
theorem regime_separation_chain {d q : ℕ}
    (hAdm : (3 ≤ q ∧ 3 ≤ d) ∨ (q = 2 ∧ 4 ≤ d)) :
    nBound d q 3 ≤ Nproj q (d - 1) ∧
    Nproj q (d - 1) ≤ unflippedThreshold d q ∧
    unflippedThreshold d q < nBound d q 2 := by
  have hq : 2 ≤ q := by rcases hAdm with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hd : 3 ≤ d := by rcases hAdm with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  exact ⟨nBound_three_le_Nproj_pred hq hd,
    Nproj_pred_le_unflippedThreshold hq hd,
    unflippedThreshold_lt_nBound_two hAdm⟩

/-- **Subfield Numerical Bound**: for every `d ≥ 3`, `s ≥ 2`, `m ≥ 2` with `q = s^m` and `q ≠ 4`,
    `Nproj s d ≤ unflippedThreshold d q`. -/
theorem Nproj_subfield_le_threshold {d s m : ℕ} (hd : 3 ≤ d) (hs : 2 ≤ s) (hm : 2 ≤ m)
    (hne4 : s ^ m ≠ 4) :
    Nproj s d ≤ unflippedThreshold d (s ^ m) := by
  have hq4 : 4 ≤ s ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ s ^ 2 := Nat.pow_le_pow_left hs 2
      _ ≤ s ^ m := Nat.pow_le_pow_right (by omega) hm
  by_cases hd4 : 4 ≤ d
  · -- Case d ≥ 4: N_d(s) < 2 s^{d-1} ≤ s^d ≤ s^{m(d-2)} = q^{d-2} ≤ N_{d-1}(q) < B(d, q)
    have h1 : Nproj s d < 2 * s ^ (d - 1) := Nproj_lt_two_mul_pow hs (by omega)
    have h2 : 2 * s ^ (d - 1) ≤ s ^ d := by
      conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
      exact Nat.mul_le_mul_right _ hs
    have hexp : d ≤ m * (d - 2) := by
      calc d ≤ 2 * (d - 2) := by omega
        _ ≤ m * (d - 2) := Nat.mul_le_mul_right _ hm
    have h3 : s ^ d ≤ (s ^ m) ^ (d - 2) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) hexp
    have h4 : (s ^ m) ^ (d - 2) ≤ Nproj (s ^ m) (d - 1) := by
      rw [show d - 1 = (d - 2) + 1 by omega, Nproj_succ_eq (by omega)]
      omega
    have h5 : Nproj (s ^ m) (d - 1) + 1 ≤ unflippedThreshold d (s ^ m) :=
      Nproj_pred_add_one_le_unflippedThreshold hq4 hd
    omega
  · -- Case d = 3
    have hd3 : d = 3 := by omega
    subst hd3
    by_cases hm3 : 3 ≤ m
    · -- Subcase m ≥ 3: N_3(s) = s^2 + s + 1 ≤ s^3 + 2 ≤ s^m + 2 = N_2(q) + 1 ≤ B(3, q)
      rw [Nproj_three hs]
      have hpow : s ^ 3 ≤ s ^ m := Nat.pow_le_pow_right (by omega) hm3
      have hpoly : s ^ 2 + s + 1 ≤ s ^ 3 + 2 := by nlinarith
      have hN2 : Nproj (s ^ m) (3 - 1) + 1 = s ^ m + 2 := by
        rw [show 3 - 1 = 2 by rfl, Nproj_two (by omega)]
      have hB := Nproj_pred_add_one_le_unflippedThreshold (d := 3) (q := s ^ m) hq4 (le_rfl)
      omega
    · -- Subcase m = 2: q = s^2 with q ≠ 4 forces s ≥ 3, so B(3, s^2) = s^2 + s + 1 = N_3(s)!
      have hm2 : m = 2 := by omega
      subst hm2
      have hs3 : 3 ≤ s := by
        by_contra hlt
        have hs2 : s = 2 := by omega
        subst hs2; exact hne4 (by norm_num)
      have hq9 : 9 ≤ s ^ 2 := by nlinarith
      have hsqrt : Nat.sqrt (s ^ 2) = s := by
        rw [sq]; exact Nat.sqrt_eq s
      rw [Nproj_three hs, unflippedThreshold, if_neg (by nlinarith),
        if_pos ⟨rfl, hq9, by rw [hsqrt]⟩, hsqrt]

end UnflippedThresholdDef

section ProjectiveCountingAndThresholdRigidity

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V] [DecidableEq V]

/-- Exact cardinality of projective directions lying in a submodule `W ≤ Module.Dual K V`:
    `|{d : Direction K V | d.rep ∈ W}| = Nproj q (finrank K W)`. -/
theorem card_directions_in_submodule (W : Submodule K (Module.Dual K V)) :
    letI : Fintype (Direction K V) := fintypeDirection
    (Finset.univ.filter (fun d : Direction K V => d.rep ∈ W)).card =
      Nproj (Fintype.card K) (Module.finrank K W) := by
  letI : Fintype (Direction K V) := fintypeDirection
  letI : Finite (Module.Dual K V) := finite_dual
  letI : Fintype (Module.Dual K V) := Fintype.ofFinite _
  letI : Fintype W := Fintype.ofFinite _
  let S : Finset (Direction K V) := Finset.univ.filter (fun d : Direction K V => d.rep ∈ W)
  let N : Finset (Module.Dual K V) := Finset.univ.filter (fun f : Module.Dual K V => f ∈ W ∧ f ≠ 0)
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hq1 : 0 < Fintype.card K - 1 := by omega
  -- Count N directly: |N| = |W| - 1 = q^(finrank W) - 1
  have hcardN : N.card = Fintype.card K ^ Module.finrank K W - 1 := by
    have hcardW : Fintype.card W = Fintype.card K ^ Module.finrank K W :=
      Module.card_eq_pow_finrank (K := K) (V := W)
    have hW_fin : (Finset.univ.filter (fun f : Module.Dual K V => f ∈ W)).card = Fintype.card W := by
      simp [Fintype.card_subtype]
    have hN_eq : N = (Finset.univ.filter (fun f : Module.Dual K V => f ∈ W)).erase 0 := by
      ext f
      simp only [N, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_comm]
    rw [hN_eq, Finset.card_erase_of_mem (by simp [W.zero_mem]), hW_fin, hcardW]
  -- Map each f ∈ N to Projectivization.mk K f hf ∈ S; every fiber has exact size q - 1!
  have hdouble : N.card = (Fintype.card K - 1) * S.card := by
    have hbij : N.card = (S ×ˢ (Finset.univ : Finset Kˣ)).card := by
      symm
      refine Finset.card_bij (fun (p : Direction K V × Kˣ) _ => (p.2 : K) • p.1.rep) ?_ ?_ ?_
      · rintro ⟨d, c⟩ hp
        simp only [Finset.mem_product, Finset.mem_univ, and_true, S, Finset.mem_filter] at hp
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨W.smul_mem (c : K) hp.2, smul_ne_zero (Units.ne_zero c) d.rep_nonzero⟩
      · rintro ⟨d₁, c₁⟩ _ ⟨d₂, c₂⟩ _ heq
        dsimp only at heq
        have hd : d₁ = d₂ := by
          rw [← Projectivization.mk_rep d₁, ← Projectivization.mk_rep d₂,
            Projectivization.mk_eq_mk_iff]
          refine ⟨c₁⁻¹ * c₂, ?_⟩
          rw [Units.smul_def, Units.val_mul, Units.val_inv_eq_inv_val, mul_smul]
          change (c₁ : K)⁻¹ • ((c₂ : K) • d₂.rep) = d₁.rep
          rw [← heq, ← mul_smul, inv_mul_cancel₀ (Units.ne_zero c₁), one_smul]
        subst hd
        have hc : (c₁ : K) = (c₂ : K) := by
          have hsub : ((c₁ : K) - (c₂ : K)) • d₁.rep = 0 := by
            ext x
            have h := congrFun (congrArg DFunLike.coe heq) x
            simp only [LinearMap.smul_apply, smul_eq_mul] at h
            simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply, sub_mul]
            exact sub_eq_zero.mpr h
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right d₁.rep_nonzero)
        exact Prod.ext rfl (Units.ext hc)
      · intro f hf
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        let d : Direction K V := Projectivization.mk K f hf.2
        obtain ⟨c, hc⟩ := Direction.exists_unit_smul_rep hf.2 (d := d) rfl
        have hdS : d ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          have hrep : d.rep = (c⁻¹ : Kˣ) • f := by rw [← hc, inv_smul_smul]
          rw [hrep]
          exact W.smul_mem _ hf.1
        exact ⟨(d, c), Finset.mem_product.mpr ⟨hdS, Finset.mem_univ c⟩, hc⟩
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_units, mul_comm]
  apply Nat.eq_of_mul_eq_mul_left hq1
  rw [Nproj_mul_sub_one, ← hcardN, hdouble]

/-- Upper bound `dirs.card ≤ Nproj q (finrank K (spanDirs dirs))` for every direction set `dirs`. -/
theorem card_dirs_le_Nproj_finrank (dirs : Finset (Direction K V)) :
    dirs.card ≤ Nproj (Fintype.card K) (Module.finrank K (spanDirs dirs)) := by
  letI : Fintype (Direction K V) := fintypeDirection
  rw [← card_directions_in_submodule (spanDirs dirs)]
  refine Finset.card_le_card fun d hd => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hd))

/-- **Phase 2.1 (Full Rank from `n > B(d, q)`)**:
    Whenever `dirs.card > B(d, q)` (in fact whenever `dirs.card > N_{d-1}(q)`), `spanDirs dirs`
    has full dimension `d = Module.finrank K V`. -/
theorem finrank_spanDirs_eq_of_gt_threshold (hAdm : Admissible K V)
    (dirs : Finset (Direction K V))
    (hn : unflippedThreshold (Module.finrank K V) (Fintype.card K) < dirs.card) :
    Module.finrank K (spanDirs dirs) = Module.finrank K V := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hd : 3 ≤ Module.finrank K V := by rcases hAdm with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hle_dual : Module.finrank K (spanDirs dirs) ≤ Module.finrank K V := by
    calc Module.finrank K (spanDirs dirs)
        ≤ Module.finrank K (Module.Dual K V) := Submodule.finrank_le _
      _ = Module.finrank K V := Subspace.dual_finrank_eq
  by_contra hne
  have hlt : Module.finrank K (spanDirs dirs) ≤ Module.finrank K V - 1 := by omega
  have h1 : dirs.card ≤ Nproj (Fintype.card K) (Module.finrank K V - 1) :=
    (card_dirs_le_Nproj_finrank dirs).trans (Nproj_mono hq hlt)
  have h2 : Nproj (Fintype.card K) (Module.finrank K V - 1) ≤
      unflippedThreshold (Module.finrank K V) (Fintype.card K) :=
    Nproj_pred_le_unflippedThreshold hq hd
  omega

/-- **Phase 2.2 (Connected Support Graph for `q ≥ 4` from `n > B(d, q)`)**:
    Whenever `q ≥ 4`, `d ≥ 3`, and `dirs.card > B(d, q)`, the coordinate support graph
    `supportGraph B hli hspan` of any retained basis `B` of `spanDirs dirs` is connected (`t = 1`). -/
theorem supportGraph_connected_of_gt_threshold (hAdm : Admissible K V)
    (hq4 : 4 ≤ Fintype.card K)
    {dirs : Finset (Direction K V)} {r : ℕ}
    (B : Fin r → Direction K V)
    (hli : LinearIndependent K (fun i => (B i).rep))
    (hspan : Submodule.span K (Set.range (fun i => (B i).rep)) = spanDirs dirs)
    (hn : unflippedThreshold (Module.finrank K V) (Fintype.card K) < dirs.card) :
    (supportGraph B hli hspan).Connected := by
  letI : Fintype (Direction K V) := fintypeDirection
  let G := supportGraph B hli hspan
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hd : 3 ≤ Module.finrank K V := by rcases hAdm with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hr_eq : r = Module.finrank K V := by
    have h1 : r = Module.finrank K (spanDirs dirs) := by
      rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
    rw [h1, finrank_spanDirs_eq_of_gt_threshold hAdm dirs hn]
  haveI : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  haveI : Finite G.ConnectedComponent :=
    Finite.of_surjective G.connectedComponentMk (fun c => c.exists_rep)
  haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  -- Show there is at most 1 connected component by counting directions per component!
  refine Classical.byContradiction fun hnotconn => ?_
  have htwo : 2 ≤ Fintype.card G.ConnectedComponent := by
    by_contra hlt2
    apply hnotconn
    refine ⟨fun i j => ?_⟩
    have hcomp_eq : G.connectedComponentMk i = G.connectedComponentMk j := by
      by_contra hne
      have hpair : ({G.connectedComponentMk i, G.connectedComponentMk j} : Finset G.ConnectedComponent).card = 2 :=
        Finset.card_pair hne
      have hle := Finset.card_le_univ ({G.connectedComponentMk i, G.connectedComponentMk j} : Finset G.ConnectedComponent)
      rw [hpair] at hle
      omega
    exact SimpleGraph.ConnectedComponent.eq.mp hcomp_eq
  -- Each component c has size f c = |{i : Fin r | comp i = c}| ≥ 1, with ∑ f c = r = d
  let f : G.ConnectedComponent → ℕ := fun c =>
    (Finset.univ.filter (fun i : Fin r => G.connectedComponentMk i = c)).card
  have hf_pos : ∀ c : G.ConnectedComponent, 1 ≤ f c := by
    intro c
    obtain ⟨i, hi⟩ := c.exists_rep
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hf_sum : ∑ c : G.ConnectedComponent, f c = r := by
    have h := Finset.card_eq_sum_card_fiberwise (f := G.connectedComponentMk)
      (s := (Finset.univ : Finset (Fin r))) (t := (Finset.univ : Finset G.ConnectedComponent))
      (fun _ _ => Finset.mem_univ _)
    simpa [f] using h.symm
  -- Also finrank K (compSpan B c) = f c
  have hfin_comp : ∀ c : G.ConnectedComponent,
      Module.finrank K (compSpan B hli hspan c) = f c := by
    intro c
    unfold compSpan
    have hli_c : LinearIndependent K (fun i : {j : Fin r // G.connectedComponentMk j = c} => (B i.val).rep) :=
      hli.comp Subtype.val Subtype.val_injective
    rw [finrank_span_eq_card hli_c, Fintype.card_subtype]
  -- Every d ∈ dirs has d.rep ∈ compSpan B c for some component c, so dirs ⊆ ⋃ c, dirsIn(compSpan B c)
  have hcover : dirs ⊆ Finset.univ.biUnion (fun c : G.ConnectedComponent =>
      Finset.univ.filter (fun d : Direction K V => d.rep ∈ compSpan B hli hspan c)) := by
    intro d hd
    obtain ⟨i₀, hi₀⟩ := (support_nonempty_and_connected B hli hspan d hd).1
    refine Finset.mem_biUnion.mpr ⟨G.connectedComponentMk i₀, Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [rep_mem_compSpan_iff B hli hspan _ hd]
    intro i hi
    exact SimpleGraph.ConnectedComponent.sound
      ((support_nonempty_and_connected B hli hspan d hd).2 i i₀ hi hi₀)
  have hcard_le : dirs.card ≤ ∑ c : G.ConnectedComponent, Nproj (Fintype.card K) (f c) := by
    calc dirs.card
        ≤ (Finset.univ.biUnion (fun c : G.ConnectedComponent =>
            Finset.univ.filter (fun d : Direction K V => d.rep ∈ compSpan B hli hspan c))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ c : G.ConnectedComponent,
            (Finset.univ.filter (fun d : Direction K V => d.rep ∈ compSpan B hli hspan c)).card :=
          Finset.card_biUnion_le
      _ = ∑ c : G.ConnectedComponent, Nproj (Fintype.card K) (f c) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [card_directions_in_submodule, hfin_comp c]
  have hsuper : ∑ c : G.ConnectedComponent, Nproj (Fintype.card K) (f c) ≤
      Nproj (Fintype.card K) (Module.finrank K V - 1) + 1 := by
    have hs := Nproj_sum_components_le hq Finset.univ htwo f (fun c _ => hf_pos c)
    rw [hf_sum] at hs
    simpa [hr_eq] using hs
  have hB := Nproj_pred_add_one_le_unflippedThreshold hq4 hd
  omega

/-- **Projective Subfield Cardinality Bound**:
    If `supportGraph` is connected with a single component `c` of full rank `r`, and `E := S.compField c`,
    then `dirs.card ≤ Nproj (Fintype.card E) r`. -/
theorem card_dirs_le_Nproj_compField
    {dirs : Finset (Direction K V)} {r : ℕ}
    {B : Fin r → Direction K V} {hB : ∀ i, B i ∈ dirs}
    {hli : LinearIndependent K (fun i => (B i).rep)}
    {hspan : Submodule.span K (Set.range (fun i => (B i).rep)) = spanDirs dirs}
    (S : AdaptedSystem B hB hli hspan)
    (hconn : (supportGraph B hli hspan).Connected)
    (c : (supportGraph B hli hspan).ConnectedComponent) :
    letI : Fintype (S.compField c) := Fintype.ofFinite _
    dirs.card ≤ Nproj (Fintype.card (S.compField c)) r := by
  letI : Fintype (S.compField c) := Fintype.ofFinite _
  let E : Subfield K := S.compField c
  let G := supportGraph B hli hspan
  have hcomp_all : ∀ i : Fin r, G.connectedComponentMk i = c := by
    obtain ⟨j₀, hj₀⟩ := c.exists_rep
    intro i
    exact (SimpleGraph.ConnectedComponent.sound (hconn i j₀)).trans hj₀
  -- Every d ∈ dirs has some nonzero S.coord d hd i₀, and dividing by it lands in E^r \ {0}
  have hex_E : ∀ (d : Direction K V) (hd : d ∈ dirs),
      ∃ v : Fin r → E, v ≠ 0 ∧ ∃ s : Kˣ, ∀ i : Fin r, (v i : K) = (s : K) * S.coord d hd i := by
    intro d hd
    obtain ⟨i₀, hi₀⟩ := (support_nonempty_and_connected B hli hspan d hd).1
    have ha₀ : S.coord d hd i₀ ≠ 0 :=
      mul_ne_zero (inv_ne_zero (Units.ne_zero _)) hi₀
    have hmem : ∀ i : Fin r, (S.coord d hd i₀)⁻¹ * S.coord d hd i ∈ E := by
      intro i
      by_cases hi : S.coord d hd i = 0
      · rw [hi, mul_zero]; exact E.zero_mem
      · rw [show (S.coord d hd i₀)⁻¹ * S.coord d hd i = S.coord d hd i / S.coord d hd i₀ by
          rw [div_eq_inv_mul]]
        apply Subfield.subset_closure
        exact ⟨d, hd, i₀, i, hcomp_all i₀, hcomp_all i, ha₀, hi, rfl⟩
    let v : Fin r → E := fun i => ⟨(S.coord d hd i₀)⁻¹ * S.coord d hd i, hmem i⟩
    have hv0 : v ≠ 0 := by
      intro h0
      have hi0 : (v i₀ : K) = 0 := congrArg (fun f : Fin r → E => (f i₀ : K)) h0
      simp only [v, inv_mul_cancel₀ ha₀] at hi0
      exact one_ne_zero hi0
    exact ⟨v, hv0, Units.mk0 (S.coord d hd i₀)⁻¹ (inv_ne_zero ha₀), fun _ => rfl⟩
  -- Map dirs injectively into Projectivization E (Fin r → E)
  letI : Fintype (Projectivization E (Fin r → E)) := Fintype.ofFinite _
  let φ : {d : Direction K V // d ∈ dirs} → Projectivization E (Fin r → E) := fun d =>
    Projectivization.mk E (Classical.choose (hex_E d.val d.property))
      (Classical.choose_spec (hex_E d.val d.property)).1
  have hφ_inj : Function.Injective φ := by
    intro d₁ d₂ heq
    obtain ⟨s₁, hs₁⟩ := (Classical.choose_spec (hex_E d₁.val d₁.property)).2
    obtain ⟨s₂, hs₂⟩ := (Classical.choose_spec (hex_E d₂.val d₂.property)).2
    obtain ⟨uE, huE⟩ := (Projectivization.mk_eq_mk_iff E _ _ _ _).mp heq
    -- uE • v₂ = v₁ in (Fin r → E) implies d₁.rep = ((s₁⁻¹ * uE * s₂) • d₂.rep) in V*!
    have hcoeff : ∀ i : Fin r,
        S.coord d₁.val d₁.property i =
          ((s₁⁻¹ : Kˣ) * (uE.val : K) * (s₂ : K)) * S.coord d₂.val d₂.property i := by
      intro i
      have h1 := congrArg (fun f : Fin r → E => (f i : K)) huE
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Subfield.coe_mul] at h1
      rw [hs₁ i, hs₂ i] at h1
      have hs1_ne : (s₁ : K) ≠ 0 := Units.ne_zero s₁
      calc S.coord d₁.val d₁.property i
          = (s₁ : K)⁻¹ * ((s₁ : K) * S.coord d₁.val d₁.property i) := by field_simp [hs1_ne]
        _ = (s₁ : K)⁻¹ * ((uE.val : K) * ((s₂ : K) * S.coord d₂.val d₂.property i)) := by rw [← h1]
        _ = ((s₁⁻¹ : Kˣ) * (uE.val : K) * (s₂ : K)) * S.coord d₂.val d₂.property i := by
            simp [Units.val_inv_eq_inv_val]; ring
    have hrep_eq : d₁.val.rep = ((s₁⁻¹ : Kˣ) * (uE.val : K) * (s₂ : K)) • d₂.val.rep := by
      ext x
      rw [S.rep_eq_sum d₁.val d₁.property x, LinearMap.smul_apply, smul_eq_mul,
        S.rep_eq_sum d₂.val d₂.property x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcoeff i]; ring
    apply Subtype.ext
    rw [← Projectivization.mk_rep d₁.val, ← Projectivization.mk_rep d₂.val,
      Projectivization.mk_eq_mk_iff]
    have hu_ne : (uE.val : K) ≠ 0 := by
      intro h0
      exact uE.ne_zero (Subtype.ext h0)
    have hlam_ne : ((s₁⁻¹ : Kˣ) * (uE.val : K) * (s₂ : K)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Units.ne_zero _) hu_ne) (Units.ne_zero _)
    exact ⟨Units.mk0 _ hlam_ne, by
      rw [hrep_eq, Units.smul_def, Units.val_mk0]⟩
  -- Compute Fintype.card (Projectivization E (Fin r → E)) = Nproj (Fintype.card E) r
  have hcard_PE : Fintype.card (Projectivization E (Fin r → E)) = Nproj (Fintype.card E) r := by
    have hs : 2 ≤ Fintype.card E := Fintype.one_lt_card
    have hs1 : 0 < Fintype.card E - 1 := by omega
    let N : Finset (Fin r → E) := Finset.univ.erase 0
    have hcardN : N.card = Fintype.card E ^ r - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have hdouble : N.card = (Fintype.card E - 1) * Fintype.card (Projectivization E (Fin r → E)) := by
      have hbij : N.card = ((Finset.univ : Finset (Projectivization E (Fin r → E))) ×ˢ
          (Finset.univ : Finset Eˣ)).card := by
        symm
        refine Finset.card_bij (fun (p : Projectivization E (Fin r → E) × Eˣ) _ => (p.2 : E) • p.1.rep) ?_ ?_ ?_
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
              rw [sub_smul]
              change (c₁ : E) • p₁.rep - (c₂ : E) • p₁.rep = 0
              rw [heq, sub_self]
            exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right p₁.rep_nonzero)
          exact Prod.ext rfl (Units.ext hc)
        · intro v hv
          have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
          let p := Projectivization.mk E v hv0
          obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff E p.rep v p.rep_nonzero hv0).mp
            (Projectivization.mk_rep p)
          refine ⟨(p, a⁻¹), Finset.mem_univ _, ?_⟩
          dsimp only
          change (a⁻¹ : Eˣ) • p.rep = v
          rw [← ha, inv_smul_smul]
      rw [hbij, Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_units, mul_comm]
    apply Nat.eq_of_mul_eq_mul_left hs1
    rw [Nproj_mul_sub_one, ← hcardN, hdouble]
  calc dirs.card = Fintype.card {d : Direction K V // d ∈ dirs} := (Fintype.card_coe dirs).symm
    _ ≤ Fintype.card (Projectivization E (Fin r → E)) := Fintype.card_le_of_injective φ hφ_inj
    _ = Nproj (Fintype.card E) r := hcard_PE

/-- **Phase 2.3 (Full Component Field for `q ≥ 5` from `n > B(d, q)`)**:
    Whenever `q ≥ 5`, `d ≥ 3`, and `dirs.card > B(d, q)`, the unique connected component `c`
    of `supportGraph` has full minimal field of definition `S.compField c = ⊤`. -/
theorem compField_eq_top_of_gt_threshold (hAdm : Admissible K V)
    (hq5 : 5 ≤ Fintype.card K)
    {dirs : Finset (Direction K V)} {r : ℕ}
    {B : Fin r → Direction K V} {hB : ∀ i, B i ∈ dirs}
    {hli : LinearIndependent K (fun i => (B i).rep)}
    {hspan : Submodule.span K (Set.range (fun i => (B i).rep)) = spanDirs dirs}
    (S : AdaptedSystem B hB hli hspan)
    (hconn : (supportGraph B hli hspan).Connected)
    (hn : unflippedThreshold (Module.finrank K V) (Fintype.card K) < dirs.card) :
    ∀ c : (supportGraph B hli hspan).ConnectedComponent, S.compField c = ⊤ := by
  have hd : 3 ≤ Module.finrank K V := by rcases hAdm with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hr_eq : r = Module.finrank K V := by
    have h1 : r = Module.finrank K (spanDirs dirs) := by
      rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
    rw [h1, finrank_spanDirs_eq_of_gt_threshold hAdm dirs hn]
  intro c
  let E : Subfield K := S.compField c
  letI : Fintype E := Fintype.ofFinite _
  -- K is a finite-dimensional vector space over E of dimension m = finrank E K; |K| = |E|^m
  haveI : Algebra E K := inferInstance
  haveI : FiniteDimensional E K := FiniteDimensional.of_fintype_basis (Basis.ofVectorSpace E K)
  have hcardK : Fintype.card K = Fintype.card E ^ Module.finrank E K :=
    Module.card_eq_pow_finrank (K := E) (V := K)
  have hs : 2 ≤ Fintype.card E := Fintype.one_lt_card
  have hm_pos : 1 ≤ Module.finrank E K := by
    by_contra hm0
    have h0 : Module.finrank E K = 0 := by omega
    rw [h0, pow_zero] at hcardK
    omega
  by_cases hm1 : Module.finrank E K = 1
  · -- If dim_E(K) = 1 then |E| = |K|, so E = ⊤!
    rw [hm1, pow_one] at hcardK
    ext x
    simp only [Subfield.mem_top, iff_true]
    have huniv : Finset.univ.filter (fun y : K => y ∈ E) = Finset.univ := by
      apply Finset.eq_univ_of_card
      simpa [Fintype.card_subtype] using hcardK.symm
    have hx : x ∈ Finset.univ.filter (fun y : K => y ∈ E) := by rw [huniv]; exact Finset.mem_univ x
    exact (Finset.mem_filter.mp hx).2
  · -- If dim_E(K) ≥ 2 then Nproj |E| d ≤ B(d, q), contradicting dirs.card > B(d, q)!
    exfalso
    have hm2 : 2 ≤ Module.finrank E K := by omega
    have hle1 : dirs.card ≤ Nproj (Fintype.card E) (Module.finrank K V) := by
      rw [← hr_eq]
      exact card_dirs_le_Nproj_compField S hconn c
    have hne4 : Fintype.card E ^ Module.finrank E K ≠ 4 := by omega
    have hle2 : Nproj (Fintype.card E) (Module.finrank K V) ≤
        unflippedThreshold (Module.finrank K V) (Fintype.card K) := by
      rw [hcardK]
      exact Nproj_subfield_le_threshold hd hs hm2 hne4
    omega

/-- **Phase 2.5a (Corollary 4.5(2) — Unflipped Partition Rigidity Above `B(d, q)`)**:
    Starting strictly from `Admissible K V` and the numerical density assumption `n > B(d, q)`
    (WITHOUT assuming full rank, connectedness, or full minimal field), every zero-fixing
    partition-preserving bijection `Ψ` is a semilinear automorphism `L ∈ ΓL(V)`. -/
theorem unflipped_partition_semilinear_of_gt_threshold (hAdm : Admissible K V)
    {dirs dirs' : Finset (Direction K V)}
    (hn : unflippedThreshold (Module.finrank K V) (Fintype.card K) < dirs.card)
    {Ψ : Equiv.Perm V} {ρ : Direction K V → Direction K V}
    (hpres : PreservesHyperplanePartitions Ψ dirs dirs' ρ) :
    ∃ L : SemilinearAuto K V, ∀ x : V, Ψ x = L.toEquiv x := by
  have hd : 3 ≤ Module.finrank K V := by rcases hAdm with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  obtain ⟨B, hB, hli, hspan⟩ := exists_retained_basis dirs
  obtain ⟨S⟩ := exists_adaptedSystem B hB hli hspan
  have hr_full : Module.finrank K (spanDirs dirs) = Module.finrank K V :=
    finrank_spanDirs_eq_of_gt_threshold hAdm dirs hn
  by_cases hq3 : Fintype.card K ≤ 3
  · obtain ⟨L, _, hL⟩ :=
      unflipped_rigid_of_full_rank_q_le_three S hr_full hq3 Ψ ρ hpres.1 hpres.2.1 hpres.2.2
    exact ⟨L, hL⟩
  · have hq4 : 4 ≤ Fintype.card K := by omega
    have hconn := supportGraph_connected_of_gt_threshold hAdm hq4 B hli hspan hn
    by_cases hqeq4 : Fintype.card K = 4
    · exact unflipped_rigid_of_full_rank_connected_q4 S hr_full (by omega) hqeq4 hconn
        Ψ ρ hpres.1 hpres.2.1 hpres.2.2
    · have hq5 : 5 ≤ Fintype.card K := by omega
      have hfullK := compField_eq_top_of_gt_threshold hAdm hq5 S hconn hn
      exact unflipped_rigid_of_full_rank_connected_fullField S hr_full (by omega) hconn hfullK
        Ψ ρ hpres.1 hpres.2.1 hpres.2.2

/-- **Phase 2.5b (Corollary 4.5(2) — Unflipped `BlockIso` Rigidity Above `B(d, q)`)**:
    Starting exclusively from an admissible `(K, V)`, two presentations `A, B`, an abstract
    unflipped `BlockIso Φ : A → B`, and `A.dirs.card > B(d, q)`, `Φ` is induced by a
    semilinear automorphism `L : SemilinearAuto K V`. -/
theorem unflipped_blockIso_semilinear_of_gt_threshold (hAdm : Admissible K V)
    {A B : Presentation K V} (Φ : BlockIso A B)
    (hunf : Φ.IsUnflippedIso)
    (hn : unflippedThreshold (Module.finrank K V) (Fintype.card K) < A.dirs.card) :
    ∃ L : SemilinearAuto K V, ∀ x : Nonzero V, (Φ.toEquiv x).val = L.toEquiv x.val := by
  have hpres := Φ.preservesHyperplanePartitions_of_unflipped hAdm hunf
  obtain ⟨L, hL⟩ := unflipped_partition_semilinear_of_gt_threshold hAdm hn hpres
  refine ⟨L, fun x => ?_⟩
  have h1 := hL x.val
  simpa [BlockIso.extendZero, dif_neg x.property] using h1

end ProjectiveCountingAndThresholdRigidity

end AffineRigidity
