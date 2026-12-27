module
public import FiniteEntropy
@[expose] public section
/-! Proportional allocation of information under column deletion. -/
namespace IngletonMission
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ}

theorem secant_prefix (f : ℕ → ℝ) (N : ℕ) (hz : f 0 = 0)
    (slope : ∀ i, i+1 < N → f (i+1) - f i ≤ f (i+2) - f (i+1))
    (l : ℕ) (hl : l ≤ N) :
    (N : ℝ) * f l ≤ (l : ℝ) * f N := by
  have compare : ∀ k < N, ∀ i ≤ k, f (i+1) - f i ≤ f (k+1) - f k := by
    intro k
    induction k with
    | zero =>
      intro _ i hi
      have he : i = 0 := Nat.eq_zero_of_le_zero hi
      rw [he]
    | succ j ih =>
      intro hj i hi
      rcases Nat.eq_or_lt_of_le hi with he | he
      · rw [he]
      · exact (ih (Nat.lt_of_succ_lt hj) i (Nat.le_of_lt_succ he)).trans (slope j hj)
  have aux : ∀ k < N, ∀ i ≤ k, f i ≤ (i : ℝ) * (f (k+1) - f k) := by
    intro k hk i
    induction i with
    | zero => intro _; simp [hz]
    | succ j ih =>
      intro hj
      have h := ih (Nat.le_of_succ_le hj)
      have g := compare k hk j (Nat.le_of_succ_le hj)
      rw [Nat.cast_succ]
      linarith
  have h : ∀ k, l ≤ k → k ≤ N → (k : ℝ) * f l ≤ (l : ℝ) * f k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ k hk ih =>
      intro ht
      have g := aux k ht l hk
      have gh := ih (Nat.le_of_succ_le ht)
      rw [Nat.cast_succ]
      linarith
  exact h N hl (le_refl N)

def givenEntropy {α β : Type} [DecidableEq α] [DecidableEq β]
    (p : Fin n → ℝ) (X : Fin n → α) (Y : Fin n → β) :=
  entropy p (pair X Y) - entropy p Y

theorem additional_condition (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    {α : Type} [DecidableEq α] (X Y : Fin n → ℕ) (Z : Fin n → α) (U U' : Fin n → ℕ)
    (refines : ∀ i j, U' i = U' j ↔ U i = U j ∧ Y i = Y j) :
    givenEntropy p X (pair U' Z) ≤ givenEntropy p X (pair U Z) := by
  have h := conditional_nonneg p hp X Y (pair U Z)
  have a : entropy p (pair Y (pair U Z)) = entropy p (pair U' Z) := by
    apply le_antisymm <;> apply refine p hp <;> simp [pair,refines] <;> grind
  have b : entropy p (pair (pair X Y) (pair U Z)) =
      entropy p (pair X (pair U' Z)) := by
    apply le_antisymm <;> apply refine p hp <;> simp [pair,refines] <;> grind
  unfold conditional at h
  unfold givenEntropy
  linarith

theorem prefix_increment (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (Z U P P' X : Fin n → ℕ)
    (adds : ∀ i j, P' i = P' j ↔ P i = P j ∧ X i = X j) :
    conditional p Z P' U - conditional p Z P U =
    givenEntropy p X (pair P U) - givenEntropy p X (pair P (pair Z U)) := by
  have e : entropy p (pair P' U) = entropy p (pair X (pair P U)) := by
    apply le_antisymm <;> apply refine p hp <;> simp [pair,adds] <;> grind
  have g : entropy p (pair (pair Z P') U) = entropy p (pair X (pair P (pair Z U))) := by
    apply le_antisymm <;> apply refine p hp <;> simp [pair,adds] <;> grind
  have h : entropy p (pair (pair Z P) U) = entropy p (pair P (pair Z U)) := by
    apply le_antisymm <;> apply refine p hp <;> simp [pair] <;> grind
  unfold conditional givenEntropy
  linarith

/-- For the unretired columns take U to encode (A,D,C) and Z the
history. The entropy hypotheses are the consequences of conditional
independence and exchangeability that the proof actually uses. -/
theorem proportional_columns (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (Z U : Fin n → ℕ) (P X : ℕ → Fin n → ℕ) (N : ℕ)
    (empty : ∀ i j, P 0 i = P 0 j)
    (adds : ∀ r, r < N → ∀ i j, P (r+1) i = P (r+1) j ↔
      P r i = P r j ∧ X r i = X r j)
    (flat : ∀ r, r+1 < N → givenEntropy p (X (r+1)) (pair (P (r+1)) U)
      = givenEntropy p (X r) (pair (P r) U))
    (exchange : ∀ r, r+1 < N →
      givenEntropy p (X (r+1)) (pair (P r) (pair Z U)) =
      givenEntropy p (X r) (pair (P r) (pair Z U)))
    (l : ℕ) (hl : l ≤ N) :
    (N : ℝ) * conditional p Z (P l) U ≤ (l : ℝ) * conditional p Z (P N) U := by
  apply secant_prefix (fun j => conditional p Z (P j) U) N _ _ l hl
  · have e : entropy p (pair (P 0) U) = entropy p U := by
      apply le_antisymm <;> apply refine p hp <;> simp [pair]
      grind
    have h : entropy p (pair (pair Z (P 0)) U) = entropy p (pair Z U) := by
      apply le_antisymm <;> apply refine p hp <;> simp [pair] <;> grind
    unfold conditional
    linarith
  · intro r hr
    have hi := Nat.lt_of_succ_lt hr
    have e := prefix_increment p hp Z U _ _ _ (adds r hi)
    have g := prefix_increment p hp Z U _ _ _ (adds (r+1) hr)
    have dec := additional_condition p hp (X (r+1)) (X r) (pair Z U) _ _ (adds r hi)
    linarith only [e,g,dec,flat r hr,exchange r hr]
end
end IngletonMission
