module
public import Bridge
@[expose] public section

/-! A quantitative certificate for independent finite horizons.
The allowed errors enter only after assembling the two scalar inequalities. -/
namespace IngletonMission
open Ingleton
noncomputable section
set_option maxHeartbeats 3000000

def discrepancy (Q m V loss : ℝ) : ℝ :=
  510724869328032045890320008529766631958560 * V + loss -
  74970866002896393251480526716418796272240 * (Q - m)

def gap (X : ℕ → Stage ℝ) (m η : ℝ) (i : ℕ) : ℝ :=
  incoming (X (i+1)) + η - outgoing m (X 0)

/-- The error in a transfer is measured directly in potential units.
No transition past the last requested index is used. -/
theorem finite_step (Q m V loss η : ℝ) (hη : 0 ≤ η)
    (X : ℕ → Stage ℝ) (i : ℕ)
    (transfer : outgoing m (X (i+1)) ≤ incoming (X (i+2)) + η)
    (pair : PairBound Q m V (loss - η) (X 0) (X (i+1))) :
    22119 * gap X m η i + 22019 * (discrepancy Q m V loss - 3*η) ≤
      100 * gap X m η (i+1) := by
  unfold PairBound at pair
  unfold gap discrepancy
  unfold outgoing incoming at transfer ⊢
  linarith only [pair, transfer, hη]

/-- The endpoint controls the initial defect with exponential precision. -/
theorem finite_bound (Q m V loss η : ℝ) (hη : 0 ≤ η)
    (X : ℕ → Stage ℝ) (N : ℕ)
    (transfer : ∀ i ≤ N, outgoing m (X i) ≤ incoming (X (i+1)) + η)
    (pairs : ∀ i < N, PairBound Q m V (loss - η) (X 0) (X (i+1))) :
    ((22119/100 : ℝ)^N - 1) * (discrepancy Q m V loss - 3*η) ≤ gap X m η N := by
  induction N with
  | zero =>
    rw [pow_zero, sub_self, zero_mul]
    have q := transfer 0 (le_refl 0)
    unfold gap
    linarith only [q]
  | succ j ih =>
    have lower := ih (fun i hi => transfer i (Nat.le_succ_of_le hi))
      (fun i hi => pairs i (Nat.lt_succ_of_lt hi))
    have step := finite_step Q m V loss η hη X j (transfer (j+1) (le_refl _))
      (pairs j (Nat.lt_succ_self _))
    rw [pow_succ]
    linarith only [step,lower]

theorem power_grows (j : ℕ) : (j : ℝ) ≤ (22119/100 : ℝ)^j - 1 := by
  induction j with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ, pow_succ]
    have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
    linarith only [hi,ih]

/-- Neither an infinite stage sequence nor a joint limit over all stages
is required. Each prescribed tolerance and horizon can use a new witness. -/
theorem bound_of_finite_experiments (Q m V loss M : ℝ)
    (tests : ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ N : ℕ, ∃ X : ℕ → Stage ℝ,
      gap X m η N ≤ M ∧
      (∀ i ≤ N, outgoing m (X i) ≤ incoming (X (i+1)) + η) ∧
      (∀ i < N, PairBound Q m V (loss - η) (X 0) (X (i+1)))) :
    discrepancy Q m V loss ≤ 0 := by
  by_contra! hd
  let η := min 1 (discrepancy Q m V loss / 6)
  have hη : 0 < η := by unfold η; exact lt_min (by linarith) (by linarith)
  have ht : 0 < discrepancy Q m V loss - 3*η := by
    have he : η ≤ discrepancy Q m V loss / 6 := min_le_right _ _
    linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (M / (discrepancy Q m V loss - 3*η))
  obtain ⟨X,endpt,transfers,pairs⟩ := tests η hη (min_le_left _ _) N
  have low := (div_lt_iff₀ ht).mp hN
  have growth := mul_le_mul_of_nonneg_right (power_grows N) ht.le
  exact (not_lt.mpr ((growth.trans
    (finite_bound Q m V loss η hη.le X N transfers pairs)).trans endpt)) low

theorem budget_of_finite_experiments {n : ℕ} (p : Fin n → ℝ) (A B C D : Fin n → ℕ)
    (Q loss M : ℝ) (hQ : Q = inputBudget p A B C D + mutualInfo p C D)
    (hl : 0 ≤ loss)
    (tests : ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ N : ℕ, ∃ X : ℕ → Stage ℝ,
      gap X (mutualInfo p C D) η N ≤ M ∧
      (∀ i ≤ N, outgoing (mutualInfo p C D) (X i) ≤ incoming (X (i+1)) + η) ∧
      (∀ i < N, PairBound Q (mutualInfo p C D) (violation p A B C D)
        (loss - η) (X 0) (X (i+1)))) :
    13806389863733270559903892756303718 * violation p A B C D ≤
      2026682205273378436466139814219397 * inputBudget p A B C D := by
  have h := bound_of_finite_experiments Q _ _ loss M tests
  unfold discrepancy at h
  rw [hQ,add_sub_cancel_right] at h
  linarith only [hl,h]

end
end IngletonMission
