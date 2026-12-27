module
public import Std
@[expose] public section
/-!
# A finite-depth certificate for a branching Ingleton bound

The interface assumes the scalar transfer inequalities and the two-stage
linear certificate. Realizability of these data from entropy tables is a
separate mathematical assertion. The companion article explains the interface.
-/
open Lean.Grind Std
namespace Ingleton
attribute [local instance] Semiring.natCast Ring.intCast
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- A repeated sum, for stating the Archimedean condition without a coercion. -/
def copies (d : R) : Nat → R
  | 0 => 0
  | i+1 => copies d i + d

/-- The six coordinates retained from a single auxiliary experiment. -/
structure Stage (K : Type) where
  s : K
  u : K
  a : K
  b : K
  e : K
  h : K

/-- The incoming potential. Here u denotes the article's R. -/
def incoming (z : Stage R) : R :=
    22019 * 279586714073582625903573391932480 * z.s
  - 22019 * 1068691116851615498293323606555454080 * z.e
  - 5839498555151042039234410478971807547520 * z.b
  + 22019 * 528513583422427417790059405806401280 * z.a

/-- The outgoing potential after applying the dependence correction. -/
def outgoing (m : R) (z : Stage R) : R :=
    22019 * 279586714073582625903573391932480 * (z.u - 5*m)
  - 22019 * 1068691116851615498293323606555454080 * (z.e + z.h)
  - 5839498555151042039234410478971807547520 * z.b
  + 22019 * 528513583422427417790059405806401280 * (z.a + z.h)

/-- The four scalar transfer conditions used here. -/
def Transfer (m : R) (z w : Stage R) : Prop :=
  z.u - 5*m ≤ w.s ∧ w.e ≤ z.e + z.h ∧ z.b = w.b ∧ w.a = z.a + z.h

/-- The two-stage inequality before any sequence limit, with the dependence
coefficient left unsimplified. It is checked separately by integer expansion. -/
def PairBound (Q m V loss : R) (z w : Stage R) : Prop :=
    279586714073582625903573391932480 * (22119*w.s - 22019*z.u - 100*w.u)
  + 1068691116851615498293323606555454080 * (22019*(z.e - w.e + z.h) + 100*w.h)
  + 5839498555151042039234410478971807547520 * (z.b - w.b)
  - 528513583422427417790059405806401280 * (22019*(z.a - w.a + z.h) + 100*w.h)
  + (74091256141051670491920692058593180499120 + 910530754487690630071640357106388398720) * m
  ≤ 74970866002896393251480526716418796272240 * Q
    - 510724869328032045890320008529766631958560 * V - loss

/-- Scalar entries in one column history. Index 0 is the root. Other indices are decimal words of retained sizes. -/
structure History (K : Type) where
  eps : K
  theta : K
  a : K
  b : K
  p : Nat → K
  l : Nat → K
  r : Nat → K
  z : Nat → K
  m : Nat → K
  h : Nat → K
  j : Nat → K
  d : Nat → K
  f : Nat → K
  u : Nat → K
  v : Nat → K

/-- A single transfer pays for the previous outgoing potential. -/
theorem step (m : R) (z w : Stage R) (h : Transfer m z w) :
    outgoing m z ≤ incoming w := by
  unfold Transfer at h
  unfold outgoing incoming
  grind

/-- A violated target forces a linear increase at every depth. -/
theorem escape (P : Nat → R) (d : R) (hd : 0 < d)
    (h0 : 0 ≤ P 0) (hs : ∀ i, 22119 * P i + 22019 * d ≤ 100 * P (i+1))
    (j : Nat) : 0 ≤ P j ∧ copies d j ≤ P j := by
  induction j with
  | zero => exact ⟨h0, h0⟩
  | succ i ih =>
    have hi := hs i
    rw [copies]
    grind

/-- Bounded experiments over any Archimedean linearly ordered commutative
ring obey the bound with a retained initial slack. No summation of infinite series. -/
theorem remainder (Q m V loss : R) (X : Nat → Stage R)
    (arch : ∀ d M : R, 0 < d → ∃ j : Nat, M < copies d j)
    (bounded : ∃ M : R, ∀ j : Nat, incoming (X (j+1)) ≤ M)
    (ht : ∀ j : Nat, Transfer m (X j) (X (j+1)))
    (hb : ∀ j : Nat, PairBound Q m V loss (X 0) (X (j+1))) :
    510724869328032045890320008529766631958560 * V + loss ≤
      74970866002896393251480526716418796272240 * (Q-m) := by
  let d := 510724869328032045890320008529766631958560 * V + loss -
    74970866002896393251480526716418796272240 * (Q-m)
  let P := fun i : Nat => incoming (X (i+1)) - outgoing m (X 0)
  have h0 : 0 ≤ P 0 := by
    have h := step m _ _ (ht 0)
    dsimp only [P]
    grind
  have hs : ∀ i : Nat, 22119 * P i + 22019 * d ≤ 100 * P (i+1) := by
    intro i
    have h := step m _ _ (ht (i+1))
    have b := hb i
    unfold PairBound at b
    dsimp only [P, d]
    unfold outgoing incoming at h ⊢
    grind
  by_cases hd : 0 < d
  · obtain ⟨M, hM⟩ := bounded
    obtain ⟨j, hj⟩ := arch d (M - outgoing m (X 0)) hd
    have hl := (escape P d hd h0 hs j).2
    have hu := hM j
    dsimp only [P] at hl
    grind
  · dsimp only [d] at hd
    grind

/-- Bounded experiments over any Archimedean linearly ordered commutative
ring obey the reduced rational bound. No summation of infinite series. -/
theorem closure (Q m V loss : R) (hloss : 0 ≤ loss) (X : Nat → Stage R)
    (arch : ∀ d M : R, 0 < d → ∃ j : Nat, M < copies d j)
    (bounded : ∃ M : R, ∀ j : Nat, incoming (X (j+1)) ≤ M)
    (ht : ∀ j : Nat, Transfer m (X j) (X (j+1)))
    (hb : ∀ j : Nat, PairBound Q m V loss (X 0) (X (j+1))) :
    13806389863733270559903892756303718 * V ≤ 2026682205273378436466139814219397 * (Q-m) := by
  have h := remainder Q m V loss X arch bounded ht hb
  grind

/-- Strict comparison to the previous normalized coefficient. -/
theorem comparison : (4800417815565836610382078943962 : Nat) * 2026682205273378436466139814219397 <
    704668017067526040753740950135 * 13806389863733270559903892756303718 := by
  decide

/-- Addition of two certified slacks. -/
theorem plusSlack {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  grind

/-- Scaling an inequality by a nonnegative coefficient. -/
theorem timesSlack {a : R} (k : Nat) (ha : 0 ≤ a) : 0 ≤ (k : R) * a := by
  have hk : (0 : R) ≤ (k : R) := by grind
  have h := OrderedRing.mul_le_mul_of_nonneg_left ha hk
  grind

/-- Tree 1. Row order agrees with trees.json. -/
def rows1 (s : History R) : Prop :=
  (0 ≤ -(s.p 0)) ∧
  (0 ≤ (s.eps) - (s.l 0)) ∧
  (0 ≤ (s.z 0)) ∧
  (0 ≤ (s.v 0)) ∧
  (0 ≤ (s.z 0) - (s.m 0)) ∧
  (0 ≤ (s.p 0) + 6 * (s.eps) - (s.z 0) - (s.p 6) - (s.r 6)) ∧
  (0 ≤ (s.l 0) + (s.eps) + (s.m 0) + (s.r 6) + (s.z 6) - (s.z 0) - (s.theta) - (s.u 6) - (s.v 0) - (s.l 6)) ∧
  (0 ≤ (s.v 6)) ∧
  (0 ≤ (s.u 6)) ∧
  (0 ≤ (s.z 6) - (s.m 6)) ∧
  (0 ≤ 4 * (s.p 6) + 20 * (s.eps) - 4 * (s.z 6) - 5 * (s.p 64) - 5 * (s.r 64)) ∧
  (0 ≤ (s.l 6) + (s.eps) + (s.m 6) + (s.r 64) + (s.z 64) - (s.z 6) - (s.theta) - (s.u 64) - (s.v 6) - (s.l 64)) ∧
  (0 ≤ (s.v 64)) ∧
  (0 ≤ (s.u 64)) ∧
  (0 ≤ 4 * (s.eps) - (s.r 64)) ∧
  (0 ≤ (s.r 64) - (s.d 64)) ∧
  (0 ≤ (s.h 64) - (s.z 64)) ∧
  (0 ≤ (s.z 64) - (s.m 64)) ∧
  (0 ≤ (s.p 64) - (s.z 64) - 3 * (s.h 64)) ∧
  (0 ≤ (s.b) + 4 * (s.eps) + 3 * (s.z 64) + 3 * (s.h 64) + (s.u 6) + (s.v 6) + (s.u 64) + (s.v 64) + (s.r 64) + (s.l 0) + (s.m 0) + 2 * (s.d 6) + 2 * (s.f 6) + 2 * (s.d 64) + (s.f 64) - (s.m 64) - (s.z 0) - (s.v 0) - (s.a)) ∧
  (0 ≤ 3 * (s.p 64) + 9 * (s.eps) - 3 * (s.z 64) - 3 * (s.p 643) - 3 * (s.r 643)) ∧
  (0 ≤ (s.l 64) + (s.eps) + (s.m 64) + (s.r 643) + (s.z 643) - (s.z 64) - (s.theta) - (s.u 643) - (s.v 64) - (s.l 643)) ∧
  (0 ≤ (s.v 643)) ∧
  (0 ≤ (s.u 643)) ∧
  (0 ≤ (s.z 643) - (s.m 643)) ∧
  (0 ≤ (s.p 643) - (s.z 643) - 2 * (s.h 643)) ∧
  (0 ≤ 2 * (s.p 643) + 4 * (s.eps) - 2 * (s.z 643) - 2 * (s.p 6432) - 2 * (s.r 6432)) ∧
  (0 ≤ (s.l 643) + (s.eps) + (s.m 643) + (s.r 6432) + (s.z 6432) - (s.z 643) - (s.theta) - (s.u 6432) - (s.v 643) - (s.l 6432)) ∧
  (0 ≤ (s.z 643) + (s.r 643) - (s.eps)) ∧
  (0 ≤ (s.b) + 2 * (s.l 643) + (s.h 643) + (s.eps) + (s.m 643) - (s.z 643) - (s.v 643) - (s.d 6) - (s.f 6) - (s.d 64) - (s.f 64) - (s.d 643) - (s.f 643)) ∧
  (0 ≤ (s.u 6432)) ∧
  (0 ≤ (s.r 6432) - (s.d 6432)) ∧
  (0 ≤ (s.p 6432) - (s.z 6432) - (s.h 6432)) ∧
  (0 ≤ (s.b) + 2 * (s.l 6432) + (s.h 6432) + (s.eps) + (s.m 6432) - (s.z 6432) - (s.v 6432) - (s.d 6) - (s.f 6) - (s.d 64) - (s.f 64) - (s.d 643) - (s.f 643) - (s.d 6432) - (s.f 6432)) ∧
  (0 ≤ (s.b) + 4 * (s.eps) + 3 * (s.z 6432) + 3 * (s.h 6432) + (s.u 643) + (s.v 643) + (s.u 6432) + (s.v 6432) + (s.r 6432) + (s.l 64) + (s.m 64) + 2 * (s.d 643) + 2 * (s.f 643) + 2 * (s.d 6432) + (s.f 6432) - (s.m 6432) - (s.z 64) - (s.v 64) - (s.a)) ∧
  (0 ≤ 5 * (s.p 6) + 25 * (s.eps) - 5 * (s.z 6) - 5 * (s.p 65) - 5 * (s.r 65)) ∧
  (0 ≤ (s.l 6) + (s.eps) + (s.m 6) + (s.r 65) + (s.z 65) - (s.z 6) - (s.theta) - (s.u 65) - (s.v 6) - (s.l 65)) ∧
  (0 ≤ (s.v 65)) ∧
  (0 ≤ (s.u 65)) ∧
  (0 ≤ 5 * (s.eps) - (s.r 65)) ∧
  (0 ≤ (s.r 65) - (s.d 65)) ∧
  (0 ≤ (s.h 65) - (s.z 65)) ∧
  (0 ≤ (s.z 65) - (s.m 65)) ∧
  (0 ≤ (s.p 65) - (s.z 65) - 4 * (s.h 65)) ∧
  (0 ≤ (s.b) + 4 * (s.eps) + 3 * (s.z 65) + 3 * (s.h 65) + (s.u 6) + (s.v 6) + (s.u 65) + (s.v 65) + (s.r 65) + (s.l 0) + (s.m 0) + 2 * (s.d 6) + 2 * (s.f 6) + 2 * (s.d 65) + (s.f 65) - (s.m 65) - (s.z 0) - (s.v 0) - (s.a)) ∧
  (0 ≤ 4 * (s.p 65) + 16 * (s.eps) - 4 * (s.z 65) - 4 * (s.p 654) - 4 * (s.r 654)) ∧
  (0 ≤ (s.l 65) + (s.eps) + (s.m 65) + (s.r 654) + (s.z 654) - (s.z 65) - (s.theta) - (s.u 654) - (s.v 65) - (s.l 654)) ∧
  (0 ≤ (s.v 654)) ∧
  (0 ≤ (s.u 654)) ∧
  (0 ≤ 4 * (s.eps) - (s.r 654)) ∧
  (0 ≤ (s.r 654) - (s.d 654)) ∧
  (0 ≤ (s.h 654) - (s.z 654)) ∧
  (0 ≤ (s.z 654) - (s.m 654)) ∧
  (0 ≤ (s.p 654) - (s.z 654) - 3 * (s.h 654)) ∧
  (0 ≤ 2 * (s.p 654) + 6 * (s.eps) - 2 * (s.z 654) - 3 * (s.p 6542) - 3 * (s.r 6542)) ∧
  (0 ≤ (s.l 654) + (s.eps) + (s.m 654) + (s.r 6542) + (s.z 6542) - (s.z 654) - (s.theta) - (s.u 6542) - (s.v 654) - (s.l 6542)) ∧
  (0 ≤ (s.u 6542)) ∧
  (0 ≤ (s.r 6542) - (s.d 6542)) ∧
  (0 ≤ (s.p 6542) - (s.z 6542) - (s.h 6542)) ∧
  (0 ≤ (s.b) + 2 * (s.l 6542) + (s.h 6542) + (s.eps) + (s.m 6542) - (s.z 6542) - (s.v 6542) - (s.d 6) - (s.f 6) - (s.d 65) - (s.f 65) - (s.d 654) - (s.f 654) - (s.d 6542) - (s.f 6542)) ∧
  (0 ≤ (s.b) + 5 * (s.eps) + 3 * (s.z 6542) + 3 * (s.h 6542) + (s.u 65) + (s.v 65) + (s.u 654) + (s.v 654) + (s.u 6542) + (s.v 6542) + (s.r 654) + 2 * (s.l 6) + 2 * (s.m 6) + 2 * (s.h 654) + 2 * (s.z 654) + 4 * (s.d 65) + 4 * (s.f 65) + 4 * (s.d 654) + 3 * (s.f 654) + (s.r 6542) + 2 * (s.d 6542) + (s.f 6542) - (s.m 6542) - 2 * (s.z 6) - 2 * (s.v 6) - 2 * (s.a)) ∧
  (0 ≤ 3 * (s.p 654) + 9 * (s.eps) - 3 * (s.z 654) - 3 * (s.p 6543) - 3 * (s.r 6543)) ∧
  (0 ≤ (s.l 654) + (s.eps) + (s.m 654) + (s.r 6543) + (s.z 6543) - (s.z 654) - (s.theta) - (s.u 6543) - (s.v 654) - (s.l 6543)) ∧
  (0 ≤ (s.v 6543)) ∧
  (0 ≤ (s.u 6543)) ∧
  (0 ≤ 3 * (s.eps) - (s.r 6543)) ∧
  (0 ≤ (s.r 6543) - (s.d 6543)) ∧
  (0 ≤ (s.h 6543) - (s.z 6543)) ∧
  (0 ≤ (s.z 6543) - (s.m 6543)) ∧
  (0 ≤ (s.p 6543) - (s.z 6543) - 2 * (s.h 6543)) ∧
  (0 ≤ 2 * (s.p 6543) + 4 * (s.eps) - 2 * (s.z 6543) - 2 * (s.p 65432) - 2 * (s.r 65432)) ∧
  (0 ≤ (s.l 6543) + (s.eps) + (s.m 6543) + (s.r 65432) + (s.z 65432) - (s.z 6543) - (s.theta) - (s.u 65432) - (s.v 6543) - (s.l 65432)) ∧
  (0 ≤ (s.b) + 2 * (s.l 6543) + (s.h 6543) + (s.eps) + (s.m 6543) - (s.z 6543) - (s.v 6543) - (s.d 6) - (s.f 6) - (s.d 65) - (s.f 65) - (s.d 654) - (s.f 654) - (s.d 6543) - (s.f 6543)) ∧
  (0 ≤ (s.u 65432)) ∧
  (0 ≤ (s.r 65432) - (s.d 65432)) ∧
  (0 ≤ (s.p 65432) - (s.z 65432) - (s.h 65432)) ∧
  (0 ≤ (s.b) + 2 * (s.l 65432) + (s.h 65432) + (s.eps) + (s.m 65432) - (s.z 65432) - (s.v 65432) - (s.d 6) - (s.f 6) - (s.d 65) - (s.f 65) - (s.d 654) - (s.f 654) - (s.d 6543) - (s.f 6543) - (s.d 65432) - (s.f 65432)) ∧
  (0 ≤ (s.b) + 5 * (s.eps) + 3 * (s.z 65432) + 3 * (s.h 65432) + (s.u 654) + (s.v 654) + (s.u 6543) + (s.v 6543) + (s.u 65432) + (s.v 65432) + (s.r 6543) + 2 * (s.l 65) + 2 * (s.m 65) + 2 * (s.h 6543) + 2 * (s.z 6543) + 4 * (s.d 654) + 4 * (s.f 654) + 4 * (s.d 6543) + 3 * (s.f 6543) + (s.r 65432) + 2 * (s.d 65432) + (s.f 65432) - (s.m 65432) - 2 * (s.z 65) - 2 * (s.v 65) - 2 * (s.a)) ∧
  (0 ≤ (s.b) + 4 * (s.eps) + 3 * (s.z 65432) + 3 * (s.h 65432) + (s.u 6543) + (s.v 6543) + (s.u 65432) + (s.v 65432) + (s.r 65432) + (s.l 654) + (s.m 654) + 2 * (s.d 6543) + 2 * (s.f 6543) + 2 * (s.d 65432) + (s.f 65432) - (s.m 65432) - (s.z 654) - (s.v 654) - (s.a))

/-- Projection 1 for arbitrary common-prefix assignments meeting its hypotheses. -/
theorem tree1 (s : History R) (h : rows1 s) :
    279000 * s.a + 2136600 * s.theta ≤ 15107400 * s.eps + 469800 * s.b := by
  unfold rows1 at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78⟩
  have v0 := timesSlack 624600 h0
  have v1 := timesSlack 739800 h1
  have v2 := timesSlack 624600 h2
  have v3 := timesSlack 739800 h3
  have v4 := timesSlack 739800 h4
  have v5 := timesSlack 624600 h5
  have v6 := timesSlack 624600 h6
  have v7 := timesSlack 509400 h7
  have v8 := timesSlack 509400 h8
  have v9 := timesSlack 624600 h9
  have v10 := timesSlack 71820 h10
  have v11 := timesSlack 252000 h11
  have v12 := timesSlack 151200 h12
  have v13 := timesSlack 151200 h13
  have v14 := timesSlack 94500 h14
  have v15 := timesSlack 100800 h15
  have v16 := timesSlack 94500 h16
  have v17 := timesSlack 151200 h17
  have v18 := timesSlack 132300 h18
  have v19 := timesSlack 100800 h19
  have v20 := timesSlack 75600 h20
  have v21 := timesSlack 201600 h21
  have v22 := timesSlack 100800 h22
  have v23 := timesSlack 151200 h23
  have v24 := timesSlack 151200 h24
  have v25 := timesSlack 25200 h25
  have v26 := timesSlack 100800 h26
  have v27 := timesSlack 100800 h27
  have v28 := timesSlack 25200 h28
  have v29 := timesSlack 50400 h29
  have v30 := timesSlack 50400 h30
  have v31 := timesSlack 50400 h31
  have v32 := timesSlack 201600 h32
  have v33 := timesSlack 50400 h33
  have v34 := timesSlack 50400 h34
  have v35 := timesSlack 67464 h35
  have v36 := timesSlack 315000 h36
  have v37 := timesSlack 271800 h37
  have v38 := timesSlack 271800 h38
  have v39 := timesSlack 6480 h39
  have v40 := timesSlack 14400 h40
  have v41 := timesSlack 6480 h41
  have v42 := timesSlack 300600 h42
  have v43 := timesSlack 12420 h43
  have v44 := timesSlack 14400 h44
  have v45 := timesSlack 81225 h45
  have v46 := timesSlack 293400 h46
  have v47 := timesSlack 253800 h47
  have v48 := timesSlack 253800 h48
  have v49 := timesSlack 26100 h49
  have v50 := timesSlack 28800 h50
  have v51 := timesSlack 26100 h51
  have v52 := timesSlack 293400 h52
  have v53 := timesSlack 27900 h53
  have v54 := timesSlack 38400 h54
  have v55 := timesSlack 57600 h55
  have v56 := timesSlack 28800 h56
  have v57 := timesSlack 28800 h57
  have v58 := timesSlack 115200 h58
  have v59 := timesSlack 28800 h59
  have v60 := timesSlack 28800 h60
  have v61 := timesSlack 73400 h61
  have v62 := timesSlack 201600 h62
  have v63 := timesSlack 100800 h63
  have v64 := timesSlack 156600 h64
  have v65 := timesSlack 3000 h65
  have v66 := timesSlack 10800 h66
  have v67 := timesSlack 3000 h67
  have v68 := timesSlack 145800 h68
  have v69 := timesSlack 40200 h69
  have v70 := timesSlack 90000 h70
  have v71 := timesSlack 90000 h71
  have v72 := timesSlack 55800 h72
  have v73 := timesSlack 45000 h73
  have v74 := timesSlack 45000 h74
  have v75 := timesSlack 180000 h75
  have v76 := timesSlack 45000 h76
  have v77 := timesSlack 10800 h77
  have v78 := timesSlack 34200 h78
  have w0 := plusSlack v0 v1
  have w1 := plusSlack v2 v3
  have w2 := plusSlack v4 v5
  have w3 := plusSlack v6 v7
  have w4 := plusSlack v8 v9
  have w5 := plusSlack v10 v11
  have w6 := plusSlack v12 v13
  have w7 := plusSlack v14 v15
  have w8 := plusSlack v16 v17
  have w9 := plusSlack v18 v19
  have w10 := plusSlack v20 v21
  have w11 := plusSlack v22 v23
  have w12 := plusSlack v24 v25
  have w13 := plusSlack v26 v27
  have w14 := plusSlack v28 v29
  have w15 := plusSlack v30 v31
  have w16 := plusSlack v32 v33
  have w17 := plusSlack v34 v35
  have w18 := plusSlack v36 v37
  have w19 := plusSlack v38 v39
  have w20 := plusSlack v40 v41
  have w21 := plusSlack v42 v43
  have w22 := plusSlack v44 v45
  have w23 := plusSlack v46 v47
  have w24 := plusSlack v48 v49
  have w25 := plusSlack v50 v51
  have w26 := plusSlack v52 v53
  have w27 := plusSlack v54 v55
  have w28 := plusSlack v56 v57
  have w29 := plusSlack v58 v59
  have w30 := plusSlack v60 v61
  have w31 := plusSlack v62 v63
  have w32 := plusSlack v64 v65
  have w33 := plusSlack v66 v67
  have w34 := plusSlack v68 v69
  have w35 := plusSlack v70 v71
  have w36 := plusSlack v72 v73
  have w37 := plusSlack v74 v75
  have w38 := plusSlack v76 v77
  have w39 := plusSlack w0 w1
  have w40 := plusSlack w2 w3
  have w41 := plusSlack w4 w5
  have w42 := plusSlack w6 w7
  have w43 := plusSlack w8 w9
  have w44 := plusSlack w10 w11
  have w45 := plusSlack w12 w13
  have w46 := plusSlack w14 w15
  have w47 := plusSlack w16 w17
  have w48 := plusSlack w18 w19
  have w49 := plusSlack w20 w21
  have w50 := plusSlack w22 w23
  have w51 := plusSlack w24 w25
  have w52 := plusSlack w26 w27
  have w53 := plusSlack w28 w29
  have w54 := plusSlack w30 w31
  have w55 := plusSlack w32 w33
  have w56 := plusSlack w34 w35
  have w57 := plusSlack w36 w37
  have w58 := plusSlack w38 v78
  have w59 := plusSlack w39 w40
  have w60 := plusSlack w41 w42
  have w61 := plusSlack w43 w44
  have w62 := plusSlack w45 w46
  have w63 := plusSlack w47 w48
  have w64 := plusSlack w49 w50
  have w65 := plusSlack w51 w52
  have w66 := plusSlack w53 w54
  have w67 := plusSlack w55 w56
  have w68 := plusSlack w57 w58
  have w69 := plusSlack w59 w60
  have w70 := plusSlack w61 w62
  have w71 := plusSlack w63 w64
  have w72 := plusSlack w65 w66
  have w73 := plusSlack w67 w68
  have w74 := plusSlack w69 w70
  have w75 := plusSlack w71 w72
  have w76 := plusSlack w74 w75
  have w77 := plusSlack w76 w73
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48 v49 v50 v51 v52 v53 v54 v55 v56 v57 v58 v59 v60 v61 v62 v63 v64 v65 v66 v67 v68 v69 v70 v71 v72 v73 v74 v75 v76 v77 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 w32 w33 w34 w35 w36 w37 w38 v78 w39 w40 w41 w42 w43 w44 w45 w46 w47 w48 w49 w50 w51 w52 w53 w54 w55 w56 w57 w58 w59 w60 w61 w62 w63 w64 w65 w66 w67 w68 w69 w70 w71 w72 w74 w75 w76 w73
  grind

/-- Tree 2. Row order agrees with trees.json. -/
def rows2 (s : History R) : Prop :=
  (0 ≤ -(s.p 0)) ∧
  (0 ≤ (s.eps) - (s.l 0)) ∧
  (0 ≤ (s.z 0)) ∧
  (0 ≤ (s.v 0)) ∧
  (0 ≤ (s.z 0) - (s.m 0)) ∧
  (0 ≤ (s.p 0) + 6 * (s.eps) - (s.z 0) - (s.p 6) - (s.r 6)) ∧
  (0 ≤ (s.l 0) + (s.eps) + (s.m 0) + (s.r 6) + (s.z 6) - (s.z 0) - (s.theta) - (s.u 6) - (s.v 0) - (s.l 6)) ∧
  (0 ≤ (s.v 6)) ∧
  (0 ≤ (s.u 6)) ∧
  (0 ≤ (s.z 6) - (s.m 6)) ∧
  (0 ≤ 4 * (s.p 6) + 20 * (s.eps) - 4 * (s.z 6) - 5 * (s.p 64) - 5 * (s.r 64)) ∧
  (0 ≤ (s.l 6) + (s.eps) + (s.m 6) + (s.r 64) + (s.z 64) - (s.z 6) - (s.theta) - (s.u 64) - (s.v 6) - (s.l 64)) ∧
  (0 ≤ (s.v 64)) ∧
  (0 ≤ (s.u 64)) ∧
  (0 ≤ 4 * (s.eps) - (s.r 64)) ∧
  (0 ≤ (s.r 64) - (s.d 64)) ∧
  (0 ≤ (s.h 64) - (s.z 64)) ∧
  (0 ≤ (s.z 64) - (s.m 64)) ∧
  (0 ≤ (s.p 64) - (s.z 64) - 3 * (s.h 64)) ∧
  (0 ≤ (s.b) + 4 * (s.eps) + 3 * (s.z 64) + 3 * (s.h 64) + (s.u 6) + (s.v 6) + (s.u 64) + (s.v 64) + (s.r 64) + (s.l 0) + (s.m 0) + 2 * (s.d 6) + 2 * (s.f 6) + 2 * (s.d 64) + (s.f 64) - (s.m 64) - (s.z 0) - (s.v 0) - (s.a)) ∧
  (0 ≤ 3 * (s.p 64) + 9 * (s.eps) - 3 * (s.z 64) - 3 * (s.p 643) - 3 * (s.r 643)) ∧
  (0 ≤ (s.l 64) + (s.eps) + (s.m 64) + (s.r 643) + (s.z 643) - (s.z 64) - (s.theta) - (s.u 643) - (s.v 64) - (s.l 643)) ∧
  (0 ≤ (s.v 643)) ∧
  (0 ≤ (s.u 643)) ∧
  (0 ≤ (s.z 643) - (s.m 643)) ∧
  (0 ≤ (s.p 643) - (s.z 643) - 2 * (s.h 643)) ∧
  (0 ≤ 2 * (s.p 643) + 4 * (s.eps) - 2 * (s.z 643) - 2 * (s.p 6432) - 2 * (s.r 6432)) ∧
  (0 ≤ (s.l 643) + (s.eps) + (s.m 643) + (s.r 6432) + (s.z 6432) - (s.z 643) - (s.theta) - (s.u 6432) - (s.v 643) - (s.l 6432)) ∧
  (0 ≤ (s.z 643) + (s.r 643) - (s.eps)) ∧
  (0 ≤ (s.b) + 2 * (s.l 643) + (s.h 643) + (s.eps) + (s.m 643) - (s.z 643) - (s.v 643) - (s.d 6) - (s.f 6) - (s.d 64) - (s.f 64) - (s.d 643) - (s.f 643)) ∧
  (0 ≤ (s.u 6432)) ∧
  (0 ≤ (s.r 6432) - (s.d 6432)) ∧
  (0 ≤ (s.p 6432) - (s.z 6432) - (s.h 6432)) ∧
  (0 ≤ (s.b) + 2 * (s.l 6432) + (s.h 6432) + (s.eps) + (s.m 6432) - (s.z 6432) - (s.v 6432) - (s.d 6) - (s.f 6) - (s.d 64) - (s.f 64) - (s.d 643) - (s.f 643) - (s.d 6432) - (s.f 6432)) ∧
  (0 ≤ (s.b) + 4 * (s.eps) + 3 * (s.z 6432) + 3 * (s.h 6432) + (s.u 643) + (s.v 643) + (s.u 6432) + (s.v 6432) + (s.r 6432) + (s.l 64) + (s.m 64) + 2 * (s.d 643) + 2 * (s.f 643) + 2 * (s.d 6432) + (s.f 6432) - (s.m 6432) - (s.z 64) - (s.v 64) - (s.a)) ∧
  (0 ≤ 5 * (s.p 6) + 25 * (s.eps) - 5 * (s.z 6) - 5 * (s.p 65) - 5 * (s.r 65)) ∧
  (0 ≤ (s.l 6) + (s.eps) + (s.m 6) + (s.r 65) + (s.z 65) - (s.z 6) - (s.theta) - (s.u 65) - (s.v 6) - (s.l 65)) ∧
  (0 ≤ (s.v 65)) ∧
  (0 ≤ (s.u 65)) ∧
  (0 ≤ (s.r 65) - (s.d 65)) ∧
  (0 ≤ (s.z 65) - (s.m 65)) ∧
  (0 ≤ (s.p 65) - (s.z 65) - 4 * (s.h 65)) ∧
  (0 ≤ (s.b) + 4 * (s.eps) + 3 * (s.z 65) + 3 * (s.h 65) + (s.u 6) + (s.v 6) + (s.u 65) + (s.v 65) + (s.r 65) + (s.l 0) + (s.m 0) + 2 * (s.d 6) + 2 * (s.f 6) + 2 * (s.d 65) + (s.f 65) - (s.m 65) - (s.z 0) - (s.v 0) - (s.a)) ∧
  (0 ≤ 4 * (s.p 65) + 16 * (s.eps) - 4 * (s.z 65) - 4 * (s.p 654) - 4 * (s.r 654)) ∧
  (0 ≤ (s.l 65) + (s.eps) + (s.m 65) + (s.r 654) + (s.z 654) - (s.z 65) - (s.theta) - (s.u 654) - (s.v 65) - (s.l 654)) ∧
  (0 ≤ (s.v 654)) ∧
  (0 ≤ (s.u 654)) ∧
  (0 ≤ 4 * (s.eps) - (s.r 654)) ∧
  (0 ≤ (s.r 654) - (s.d 654)) ∧
  (0 ≤ (s.h 654) - (s.z 654)) ∧
  (0 ≤ (s.z 654) - (s.m 654)) ∧
  (0 ≤ (s.p 654) - (s.z 654) - 3 * (s.h 654)) ∧
  (0 ≤ 2 * (s.p 654) + 6 * (s.eps) - 2 * (s.z 654) - 3 * (s.p 6542) - 3 * (s.r 6542)) ∧
  (0 ≤ (s.l 654) + (s.eps) + (s.m 654) + (s.r 6542) + (s.z 6542) - (s.z 654) - (s.theta) - (s.u 6542) - (s.v 654) - (s.l 6542)) ∧
  (0 ≤ (s.u 6542)) ∧
  (0 ≤ (s.r 6542) - (s.d 6542)) ∧
  (0 ≤ (s.p 6542) - (s.z 6542) - (s.h 6542)) ∧
  (0 ≤ (s.b) + 2 * (s.l 6542) + (s.h 6542) + (s.eps) + (s.m 6542) - (s.z 6542) - (s.v 6542) - (s.d 6) - (s.f 6) - (s.d 65) - (s.f 65) - (s.d 654) - (s.f 654) - (s.d 6542) - (s.f 6542)) ∧
  (0 ≤ (s.b) + 5 * (s.eps) + 3 * (s.z 654) + 3 * (s.h 654) + (s.u 6) + (s.v 6) + (s.u 65) + (s.v 65) + (s.u 654) + (s.v 654) + (s.r 65) + 2 * (s.l 0) + 2 * (s.m 0) + 2 * (s.h 65) + 2 * (s.z 65) + 4 * (s.d 6) + 4 * (s.f 6) + 4 * (s.d 65) + 3 * (s.f 65) + (s.r 654) + 2 * (s.d 654) + (s.f 654) - (s.m 654) - 2 * (s.z 0) - 2 * (s.v 0) - 2 * (s.a)) ∧
  (0 ≤ (s.b) + 5 * (s.eps) + 3 * (s.z 6542) + 3 * (s.h 6542) + (s.u 65) + (s.v 65) + (s.u 654) + (s.v 654) + (s.u 6542) + (s.v 6542) + (s.r 654) + 2 * (s.l 6) + 2 * (s.m 6) + 2 * (s.h 654) + 2 * (s.z 654) + 4 * (s.d 65) + 4 * (s.f 65) + 4 * (s.d 654) + 3 * (s.f 654) + (s.r 6542) + 2 * (s.d 6542) + (s.f 6542) - (s.m 6542) - 2 * (s.z 6) - 2 * (s.v 6) - 2 * (s.a)) ∧
  (0 ≤ 3 * (s.p 654) + 9 * (s.eps) - 3 * (s.z 654) - 3 * (s.p 6543) - 3 * (s.r 6543)) ∧
  (0 ≤ (s.l 654) + (s.eps) + (s.m 654) + (s.r 6543) + (s.z 6543) - (s.z 654) - (s.theta) - (s.u 6543) - (s.v 654) - (s.l 6543)) ∧
  (0 ≤ (s.v 6543)) ∧
  (0 ≤ (s.u 6543)) ∧
  (0 ≤ 3 * (s.eps) - (s.r 6543)) ∧
  (0 ≤ (s.r 6543) - (s.d 6543)) ∧
  (0 ≤ (s.h 6543) - (s.z 6543)) ∧
  (0 ≤ (s.z 6543) - (s.m 6543)) ∧
  (0 ≤ (s.p 6543) - (s.z 6543) - 2 * (s.h 6543)) ∧
  (0 ≤ 2 * (s.p 6543) + 4 * (s.eps) - 2 * (s.z 6543) - 2 * (s.p 65432) - 2 * (s.r 65432)) ∧
  (0 ≤ (s.l 6543) + (s.eps) + (s.m 6543) + (s.r 65432) + (s.z 65432) - (s.z 6543) - (s.theta) - (s.u 65432) - (s.v 6543) - (s.l 65432)) ∧
  (0 ≤ (s.b) + 2 * (s.l 6543) + (s.h 6543) + (s.eps) + (s.m 6543) - (s.z 6543) - (s.v 6543) - (s.d 6) - (s.f 6) - (s.d 65) - (s.f 65) - (s.d 654) - (s.f 654) - (s.d 6543) - (s.f 6543)) ∧
  (0 ≤ (s.u 65432)) ∧
  (0 ≤ (s.r 65432) - (s.d 65432)) ∧
  (0 ≤ (s.p 65432) - (s.z 65432) - (s.h 65432)) ∧
  (0 ≤ (s.b) + 2 * (s.l 65432) + (s.h 65432) + (s.eps) + (s.m 65432) - (s.z 65432) - (s.v 65432) - (s.d 6) - (s.f 6) - (s.d 65) - (s.f 65) - (s.d 654) - (s.f 654) - (s.d 6543) - (s.f 6543) - (s.d 65432) - (s.f 65432)) ∧
  (0 ≤ (s.b) + 5 * (s.eps) + 3 * (s.z 65432) + 3 * (s.h 65432) + (s.u 654) + (s.v 654) + (s.u 6543) + (s.v 6543) + (s.u 65432) + (s.v 65432) + (s.r 6543) + 2 * (s.l 65) + 2 * (s.m 65) + 2 * (s.h 6543) + 2 * (s.z 6543) + 4 * (s.d 654) + 4 * (s.f 654) + 4 * (s.d 6543) + 3 * (s.f 6543) + (s.r 65432) + 2 * (s.d 65432) + (s.f 65432) - (s.m 65432) - 2 * (s.z 65) - 2 * (s.v 65) - 2 * (s.a)) ∧
  (0 ≤ (s.b) + 4 * (s.eps) + 3 * (s.z 65432) + 3 * (s.h 65432) + (s.u 6543) + (s.v 6543) + (s.u 65432) + (s.v 65432) + (s.r 65432) + (s.l 654) + (s.m 654) + 2 * (s.d 6543) + 2 * (s.f 6543) + 2 * (s.d 65432) + (s.f 65432) - (s.m 65432) - (s.z 654) - (s.v 654) - (s.a))

/-- Projection 2 for arbitrary common-prefix assignments meeting its hypotheses. -/
theorem tree2 (s : History R) (h : rows2 s) :
    396720 * s.a + 3060000 * s.theta ≤ 21571200 * s.eps + 665280 * s.b := by
  unfold rows2 at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77⟩
  have v0 := timesSlack 891360 h0
  have v1 := timesSlack 1056240 h1
  have v2 := timesSlack 891360 h2
  have v3 := timesSlack 1056240 h3
  have v4 := timesSlack 1056240 h4
  have v5 := timesSlack 891360 h5
  have v6 := timesSlack 891360 h6
  have v7 := timesSlack 732960 h7
  have v8 := timesSlack 732960 h8
  have v9 := timesSlack 891360 h9
  have v10 := timesSlack 102600 h10
  have v11 := timesSlack 360000 h11
  have v12 := timesSlack 216000 h12
  have v13 := timesSlack 216000 h13
  have v14 := timesSlack 135000 h14
  have v15 := timesSlack 144000 h15
  have v16 := timesSlack 135000 h16
  have v17 := timesSlack 216000 h17
  have v18 := timesSlack 189000 h18
  have v19 := timesSlack 144000 h19
  have v20 := timesSlack 108000 h20
  have v21 := timesSlack 288000 h21
  have v22 := timesSlack 144000 h22
  have v23 := timesSlack 216000 h23
  have v24 := timesSlack 216000 h24
  have v25 := timesSlack 36000 h25
  have v26 := timesSlack 144000 h26
  have v27 := timesSlack 144000 h27
  have v28 := timesSlack 36000 h28
  have v29 := timesSlack 72000 h29
  have v30 := timesSlack 72000 h30
  have v31 := timesSlack 72000 h31
  have v32 := timesSlack 288000 h32
  have v33 := timesSlack 72000 h33
  have v34 := timesSlack 72000 h34
  have v35 := timesSlack 96192 h35
  have v36 := timesSlack 452160 h36
  have v37 := timesSlack 398160 h37
  have v38 := timesSlack 398160 h38
  have v39 := timesSlack 14400 h39
  have v40 := timesSlack 444240 h40
  have v41 := timesSlack 9180 h41
  have v42 := timesSlack 7920 h42
  have v43 := timesSlack 117945 h43
  have v44 := timesSlack 421920 h44
  have v45 := timesSlack 360720 h45
  have v46 := timesSlack 360720 h46
  have v47 := timesSlack 42300 h47
  have v48 := timesSlack 46080 h48
  have v49 := timesSlack 42300 h49
  have v50 := timesSlack 415440 h50
  have v51 := timesSlack 46980 h51
  have v52 := timesSlack 52800 h52
  have v53 := timesSlack 79200 h53
  have v54 := timesSlack 39600 h54
  have v55 := timesSlack 39600 h55
  have v56 := timesSlack 158400 h56
  have v57 := timesSlack 39600 h57
  have v58 := timesSlack 6480 h58
  have v59 := timesSlack 39600 h59
  have v60 := timesSlack 106400 h60
  have v61 := timesSlack 292320 h61
  have v62 := timesSlack 146160 h62
  have v63 := timesSlack 226800 h63
  have v64 := timesSlack 3360 h64
  have v65 := timesSlack 15120 h65
  have v66 := timesSlack 3360 h66
  have v67 := timesSlack 211680 h67
  have v68 := timesSlack 57120 h68
  have v69 := timesSlack 131040 h69
  have v70 := timesSlack 131040 h70
  have v71 := timesSlack 80640 h71
  have v72 := timesSlack 65520 h72
  have v73 := timesSlack 65520 h73
  have v74 := timesSlack 262080 h74
  have v75 := timesSlack 65520 h75
  have v76 := timesSlack 15120 h76
  have v77 := timesSlack 50400 h77
  have w0 := plusSlack v0 v1
  have w1 := plusSlack v2 v3
  have w2 := plusSlack v4 v5
  have w3 := plusSlack v6 v7
  have w4 := plusSlack v8 v9
  have w5 := plusSlack v10 v11
  have w6 := plusSlack v12 v13
  have w7 := plusSlack v14 v15
  have w8 := plusSlack v16 v17
  have w9 := plusSlack v18 v19
  have w10 := plusSlack v20 v21
  have w11 := plusSlack v22 v23
  have w12 := plusSlack v24 v25
  have w13 := plusSlack v26 v27
  have w14 := plusSlack v28 v29
  have w15 := plusSlack v30 v31
  have w16 := plusSlack v32 v33
  have w17 := plusSlack v34 v35
  have w18 := plusSlack v36 v37
  have w19 := plusSlack v38 v39
  have w20 := plusSlack v40 v41
  have w21 := plusSlack v42 v43
  have w22 := plusSlack v44 v45
  have w23 := plusSlack v46 v47
  have w24 := plusSlack v48 v49
  have w25 := plusSlack v50 v51
  have w26 := plusSlack v52 v53
  have w27 := plusSlack v54 v55
  have w28 := plusSlack v56 v57
  have w29 := plusSlack v58 v59
  have w30 := plusSlack v60 v61
  have w31 := plusSlack v62 v63
  have w32 := plusSlack v64 v65
  have w33 := plusSlack v66 v67
  have w34 := plusSlack v68 v69
  have w35 := plusSlack v70 v71
  have w36 := plusSlack v72 v73
  have w37 := plusSlack v74 v75
  have w38 := plusSlack v76 v77
  have w39 := plusSlack w0 w1
  have w40 := plusSlack w2 w3
  have w41 := plusSlack w4 w5
  have w42 := plusSlack w6 w7
  have w43 := plusSlack w8 w9
  have w44 := plusSlack w10 w11
  have w45 := plusSlack w12 w13
  have w46 := plusSlack w14 w15
  have w47 := plusSlack w16 w17
  have w48 := plusSlack w18 w19
  have w49 := plusSlack w20 w21
  have w50 := plusSlack w22 w23
  have w51 := plusSlack w24 w25
  have w52 := plusSlack w26 w27
  have w53 := plusSlack w28 w29
  have w54 := plusSlack w30 w31
  have w55 := plusSlack w32 w33
  have w56 := plusSlack w34 w35
  have w57 := plusSlack w36 w37
  have w58 := plusSlack w39 w40
  have w59 := plusSlack w41 w42
  have w60 := plusSlack w43 w44
  have w61 := plusSlack w45 w46
  have w62 := plusSlack w47 w48
  have w63 := plusSlack w49 w50
  have w64 := plusSlack w51 w52
  have w65 := plusSlack w53 w54
  have w66 := plusSlack w55 w56
  have w67 := plusSlack w57 w38
  have w68 := plusSlack w58 w59
  have w69 := plusSlack w60 w61
  have w70 := plusSlack w62 w63
  have w71 := plusSlack w64 w65
  have w72 := plusSlack w66 w67
  have w73 := plusSlack w68 w69
  have w74 := plusSlack w70 w71
  have w75 := plusSlack w73 w74
  have w76 := plusSlack w75 w72
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48 v49 v50 v51 v52 v53 v54 v55 v56 v57 v58 v59 v60 v61 v62 v63 v64 v65 v66 v67 v68 v69 v70 v71 v72 v73 v74 v75 v76 v77 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 w32 w33 w34 w35 w36 w37 w39 w40 w41 w42 w43 w44 w45 w46 w47 w48 w49 w50 w51 w52 w53 w54 w55 w56 w57 w38 w58 w59 w60 w61 w62 w63 w64 w65 w66 w67 w68 w69 w70 w71 w73 w74 w75 w72
  grind

/-- Tree 3. Row order agrees with trees.json. -/
def rows3 (s : History R) : Prop :=
  (0 ≤ -(s.p 0)) ∧
  (0 ≤ (s.eps) - (s.l 0)) ∧
  (0 ≤ (s.z 0)) ∧
  (0 ≤ (s.v 0)) ∧
  (0 ≤ (s.z 0) - (s.m 0)) ∧
  (0 ≤ (s.p 0) + 6 * (s.eps) - (s.z 0) - (s.p 6) - (s.r 6)) ∧
  (0 ≤ (s.l 0) + (s.eps) + (s.m 0) + (s.r 6) + (s.z 6) - (s.z 0) - (s.theta) - (s.u 6) - (s.v 0) - (s.l 6)) ∧
  (0 ≤ (s.v 6)) ∧
  (0 ≤ (s.u 6)) ∧
  (0 ≤ (s.z 6) - (s.m 6)) ∧
  (0 ≤ 4 * (s.p 6) + 20 * (s.eps) - 4 * (s.z 6) - 5 * (s.p 64) - 5 * (s.r 64)) ∧
  (0 ≤ (s.l 6) + (s.eps) + (s.m 6) + (s.r 64) + (s.z 64) - (s.z 6) - (s.theta) - (s.u 64) - (s.v 6) - (s.l 64)) ∧
  (0 ≤ (s.v 64)) ∧
  (0 ≤ (s.u 64)) ∧
  (0 ≤ 4 * (s.eps) - (s.r 64)) ∧
  (0 ≤ (s.r 64) - (s.d 64)) ∧
  (0 ≤ (s.h 64) - (s.z 64)) ∧
  (0 ≤ (s.z 64) - (s.m 64)) ∧
  (0 ≤ (s.p 64) - (s.z 64) - 3 * (s.h 64)) ∧
  (0 ≤ (s.b) + 4 * (s.eps) + 3 * (s.z 64) + 3 * (s.h 64) + (s.u 6) + (s.v 6) + (s.u 64) + (s.v 64) + (s.r 64) + (s.l 0) + (s.m 0) + 2 * (s.d 6) + 2 * (s.f 6) + 2 * (s.d 64) + (s.f 64) - (s.m 64) - (s.z 0) - (s.v 0) - (s.a)) ∧
  (0 ≤ 3 * (s.p 64) + 9 * (s.eps) - 3 * (s.z 64) - 3 * (s.p 643) - 3 * (s.r 643)) ∧
  (0 ≤ (s.l 64) + (s.eps) + (s.m 64) + (s.r 643) + (s.z 643) - (s.z 64) - (s.theta) - (s.u 643) - (s.v 64) - (s.l 643)) ∧
  (0 ≤ (s.v 643)) ∧
  (0 ≤ (s.u 643)) ∧
  (0 ≤ (s.r 643) - (s.d 643)) ∧
  (0 ≤ (s.z 643) - (s.m 643)) ∧
  (0 ≤ (s.p 643) - (s.z 643) - 2 * (s.h 643)) ∧
  (0 ≤ 2 * (s.p 643) + 4 * (s.eps) - 2 * (s.z 643) - 2 * (s.p 6432) - 2 * (s.r 6432)) ∧
  (0 ≤ (s.l 643) + (s.eps) + (s.m 643) + (s.r 6432) + (s.z 6432) - (s.z 643) - (s.theta) - (s.u 6432) - (s.v 643) - (s.l 6432)) ∧
  (0 ≤ (s.z 643) + (s.r 643) - (s.eps)) ∧
  (0 ≤ (s.b) + 2 * (s.l 643) + (s.h 643) + (s.eps) + (s.m 643) - (s.z 643) - (s.v 643) - (s.d 6) - (s.f 6) - (s.d 64) - (s.f 64) - (s.d 643) - (s.f 643)) ∧
  (0 ≤ (s.u 6432)) ∧
  (0 ≤ (s.r 6432) - (s.d 6432)) ∧
  (0 ≤ (s.p 6432) - (s.z 6432) - (s.h 6432)) ∧
  (0 ≤ (s.b) + 2 * (s.l 6432) + (s.h 6432) + (s.eps) + (s.m 6432) - (s.z 6432) - (s.v 6432) - (s.d 6) - (s.f 6) - (s.d 64) - (s.f 64) - (s.d 643) - (s.f 643) - (s.d 6432) - (s.f 6432)) ∧
  (0 ≤ (s.b) + 5 * (s.eps) + 3 * (s.z 643) + 3 * (s.h 643) + (s.u 6) + (s.v 6) + (s.u 64) + (s.v 64) + (s.u 643) + (s.v 643) + (s.r 64) + 2 * (s.l 0) + 2 * (s.m 0) + 2 * (s.h 64) + 2 * (s.z 64) + 4 * (s.d 6) + 4 * (s.f 6) + 4 * (s.d 64) + 3 * (s.f 64) + (s.r 643) + 2 * (s.d 643) + (s.f 643) - (s.m 643) - 2 * (s.z 0) - 2 * (s.v 0) - 2 * (s.a)) ∧
  (0 ≤ (s.b) + 4 * (s.eps) + 3 * (s.z 6432) + 3 * (s.h 6432) + (s.u 643) + (s.v 643) + (s.u 6432) + (s.v 6432) + (s.r 6432) + (s.l 64) + (s.m 64) + 2 * (s.d 643) + 2 * (s.f 643) + 2 * (s.d 6432) + (s.f 6432) - (s.m 6432) - (s.z 64) - (s.v 64) - (s.a)) ∧
  (0 ≤ 5 * (s.p 6) + 25 * (s.eps) - 5 * (s.z 6) - 5 * (s.p 65) - 5 * (s.r 65)) ∧
  (0 ≤ (s.l 6) + (s.eps) + (s.m 6) + (s.r 65) + (s.z 65) - (s.z 6) - (s.theta) - (s.u 65) - (s.v 6) - (s.l 65)) ∧
  (0 ≤ (s.v 65)) ∧
  (0 ≤ (s.u 65)) ∧
  (0 ≤ (s.r 65) - (s.d 65)) ∧
  (0 ≤ (s.z 65) - (s.m 65)) ∧
  (0 ≤ (s.p 65) - (s.z 65) - 4 * (s.h 65)) ∧
  (0 ≤ 4 * (s.p 65) + 16 * (s.eps) - 4 * (s.z 65) - 4 * (s.p 654) - 4 * (s.r 654)) ∧
  (0 ≤ (s.l 65) + (s.eps) + (s.m 65) + (s.r 654) + (s.z 654) - (s.z 65) - (s.theta) - (s.u 654) - (s.v 65) - (s.l 654)) ∧
  (0 ≤ (s.v 654)) ∧
  (0 ≤ (s.u 654)) ∧
  (0 ≤ 4 * (s.eps) - (s.r 654)) ∧
  (0 ≤ (s.r 654) - (s.d 654)) ∧
  (0 ≤ (s.h 654) - (s.z 654)) ∧
  (0 ≤ (s.z 654) - (s.m 654)) ∧
  (0 ≤ (s.p 654) - (s.z 654) - 3 * (s.h 654)) ∧
  (0 ≤ 2 * (s.p 654) + 6 * (s.eps) - 2 * (s.z 654) - 3 * (s.p 6542) - 3 * (s.r 6542)) ∧
  (0 ≤ (s.l 654) + (s.eps) + (s.m 654) + (s.r 6542) + (s.z 6542) - (s.z 654) - (s.theta) - (s.u 6542) - (s.v 654) - (s.l 6542)) ∧
  (0 ≤ (s.u 6542)) ∧
  (0 ≤ (s.r 6542) - (s.d 6542)) ∧
  (0 ≤ (s.p 6542) - (s.z 6542) - (s.h 6542)) ∧
  (0 ≤ (s.b) + 2 * (s.l 6542) + (s.h 6542) + (s.eps) + (s.m 6542) - (s.z 6542) - (s.v 6542) - (s.d 6) - (s.f 6) - (s.d 65) - (s.f 65) - (s.d 654) - (s.f 654) - (s.d 6542) - (s.f 6542)) ∧
  (0 ≤ (s.b) + 5 * (s.eps) + 3 * (s.z 654) + 3 * (s.h 654) + (s.u 6) + (s.v 6) + (s.u 65) + (s.v 65) + (s.u 654) + (s.v 654) + (s.r 65) + 2 * (s.l 0) + 2 * (s.m 0) + 2 * (s.h 65) + 2 * (s.z 65) + 4 * (s.d 6) + 4 * (s.f 6) + 4 * (s.d 65) + 3 * (s.f 65) + (s.r 654) + 2 * (s.d 654) + (s.f 654) - (s.m 654) - 2 * (s.z 0) - 2 * (s.v 0) - 2 * (s.a)) ∧
  (0 ≤ (s.b) + 5 * (s.eps) + 3 * (s.z 6542) + 3 * (s.h 6542) + (s.u 65) + (s.v 65) + (s.u 654) + (s.v 654) + (s.u 6542) + (s.v 6542) + (s.r 654) + 2 * (s.l 6) + 2 * (s.m 6) + 2 * (s.h 654) + 2 * (s.z 654) + 4 * (s.d 65) + 4 * (s.f 65) + 4 * (s.d 654) + 3 * (s.f 654) + (s.r 6542) + 2 * (s.d 6542) + (s.f 6542) - (s.m 6542) - 2 * (s.z 6) - 2 * (s.v 6) - 2 * (s.a)) ∧
  (0 ≤ 3 * (s.p 654) + 9 * (s.eps) - 3 * (s.z 654) - 3 * (s.p 6543) - 3 * (s.r 6543)) ∧
  (0 ≤ (s.l 654) + (s.eps) + (s.m 654) + (s.r 6543) + (s.z 6543) - (s.z 654) - (s.theta) - (s.u 6543) - (s.v 654) - (s.l 6543)) ∧
  (0 ≤ (s.v 6543)) ∧
  (0 ≤ (s.u 6543)) ∧
  (0 ≤ 3 * (s.eps) - (s.r 6543)) ∧
  (0 ≤ (s.r 6543) - (s.d 6543)) ∧
  (0 ≤ (s.h 6543) - (s.z 6543)) ∧
  (0 ≤ (s.z 6543) - (s.m 6543)) ∧
  (0 ≤ (s.p 6543) - (s.z 6543) - 2 * (s.h 6543)) ∧
  (0 ≤ 2 * (s.p 6543) + 4 * (s.eps) - 2 * (s.z 6543) - 2 * (s.p 65432) - 2 * (s.r 65432)) ∧
  (0 ≤ (s.l 6543) + (s.eps) + (s.m 6543) + (s.r 65432) + (s.z 65432) - (s.z 6543) - (s.theta) - (s.u 65432) - (s.v 6543) - (s.l 65432)) ∧
  (0 ≤ (s.b) + 2 * (s.l 6543) + (s.h 6543) + (s.eps) + (s.m 6543) - (s.z 6543) - (s.v 6543) - (s.d 6) - (s.f 6) - (s.d 65) - (s.f 65) - (s.d 654) - (s.f 654) - (s.d 6543) - (s.f 6543)) ∧
  (0 ≤ (s.u 65432)) ∧
  (0 ≤ (s.r 65432) - (s.d 65432)) ∧
  (0 ≤ (s.p 65432) - (s.z 65432) - (s.h 65432)) ∧
  (0 ≤ (s.b) + 2 * (s.l 65432) + (s.h 65432) + (s.eps) + (s.m 65432) - (s.z 65432) - (s.v 65432) - (s.d 6) - (s.f 6) - (s.d 65) - (s.f 65) - (s.d 654) - (s.f 654) - (s.d 6543) - (s.f 6543) - (s.d 65432) - (s.f 65432)) ∧
  (0 ≤ (s.b) + 5 * (s.eps) + 3 * (s.z 65432) + 3 * (s.h 65432) + (s.u 654) + (s.v 654) + (s.u 6543) + (s.v 6543) + (s.u 65432) + (s.v 65432) + (s.r 6543) + 2 * (s.l 65) + 2 * (s.m 65) + 2 * (s.h 6543) + 2 * (s.z 6543) + 4 * (s.d 654) + 4 * (s.f 654) + 4 * (s.d 6543) + 3 * (s.f 6543) + (s.r 65432) + 2 * (s.d 65432) + (s.f 65432) - (s.m 65432) - 2 * (s.z 65) - 2 * (s.v 65) - 2 * (s.a)) ∧
  (0 ≤ (s.b) + 4 * (s.eps) + 3 * (s.z 65432) + 3 * (s.h 65432) + (s.u 6543) + (s.v 6543) + (s.u 65432) + (s.v 65432) + (s.r 65432) + (s.l 654) + (s.m 654) + 2 * (s.d 6543) + 2 * (s.f 6543) + 2 * (s.d 65432) + (s.f 65432) - (s.m 65432) - (s.z 654) - (s.v 654) - (s.a))

/-- Projection 3 for arbitrary common-prefix assignments meeting its hypotheses. -/
theorem tree3 (s : History R) (h : rows3 s) :
    210582 * s.a + 1648782 * s.theta ≤ 11570094 * s.eps + 349470 * s.b := by
  unfold rows3 at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78⟩
  have v0 := timesSlack 476046 h0
  have v1 := timesSlack 564534 h1
  have v2 := timesSlack 476046 h2
  have v3 := timesSlack 564534 h3
  have v4 := timesSlack 564534 h4
  have v5 := timesSlack 476046 h5
  have v6 := timesSlack 476046 h6
  have v7 := timesSlack 396846 h7
  have v8 := timesSlack 396846 h8
  have v9 := timesSlack 476046 h9
  have v10 := timesSlack 51624 h10
  have v11 := timesSlack 183096 h11
  have v12 := timesSlack 111996 h12
  have v13 := timesSlack 111996 h13
  have v14 := timesSlack 67176 h14
  have v15 := timesSlack 71100 h15
  have v16 := timesSlack 67176 h16
  have v17 := timesSlack 113184 h17
  have v18 := timesSlack 93096 h18
  have v19 := timesSlack 69912 h19
  have v20 := timesSlack 55008 h20
  have v21 := timesSlack 146952 h21
  have v22 := timesSlack 72288 h22
  have v23 := timesSlack 109620 h23
  have v24 := timesSlack 1188 h24
  have v25 := timesSlack 108432 h25
  have v26 := timesSlack 20448 h26
  have v27 := timesSlack 72288 h27
  have v28 := timesSlack 72288 h28
  have v29 := timesSlack 15696 h29
  have v30 := timesSlack 37332 h30
  have v31 := timesSlack 36144 h31
  have v32 := timesSlack 36144 h32
  have v33 := timesSlack 144576 h33
  have v34 := timesSlack 36144 h34
  have v35 := timesSlack 1188 h35
  have v36 := timesSlack 36144 h36
  have v37 := timesSlack 53910 h37
  have v38 := timesSlack 253350 h38
  have v39 := timesSlack 225450 h39
  have v40 := timesSlack 225450 h40
  have v41 := timesSlack 8100 h41
  have v42 := timesSlack 253350 h42
  have v43 := timesSlack 4050 h43
  have v44 := timesSlack 66375 h44
  have v45 := timesSlack 235350 h45
  have v46 := timesSlack 198450 h46
  have v47 := timesSlack 198450 h47
  have v48 := timesSlack 25650 h48
  have v49 := timesSlack 27900 h49
  have v50 := timesSlack 25650 h50
  have v51 := timesSlack 227250 h51
  have v52 := timesSlack 29850 h52
  have v53 := timesSlack 26400 h53
  have v54 := timesSlack 39600 h54
  have v55 := timesSlack 19800 h55
  have v56 := timesSlack 19800 h56
  have v57 := timesSlack 79200 h57
  have v58 := timesSlack 19800 h58
  have v59 := timesSlack 8100 h59
  have v60 := timesSlack 19800 h60
  have v61 := timesSlack 60950 h61
  have v62 := timesSlack 167400 h62
  have v63 := timesSlack 83700 h63
  have v64 := timesSlack 130050 h64
  have v65 := timesSlack 2550 h65
  have v66 := timesSlack 9000 h66
  have v67 := timesSlack 2550 h67
  have v68 := timesSlack 121050 h68
  have v69 := timesSlack 33450 h69
  have v70 := timesSlack 74700 h70
  have v71 := timesSlack 74700 h71
  have v72 := timesSlack 46350 h72
  have v73 := timesSlack 37350 h73
  have v74 := timesSlack 37350 h74
  have v75 := timesSlack 149400 h75
  have v76 := timesSlack 37350 h76
  have v77 := timesSlack 9000 h77
  have v78 := timesSlack 28350 h78
  have w0 := plusSlack v0 v1
  have w1 := plusSlack v2 v3
  have w2 := plusSlack v4 v5
  have w3 := plusSlack v6 v7
  have w4 := plusSlack v8 v9
  have w5 := plusSlack v10 v11
  have w6 := plusSlack v12 v13
  have w7 := plusSlack v14 v15
  have w8 := plusSlack v16 v17
  have w9 := plusSlack v18 v19
  have w10 := plusSlack v20 v21
  have w11 := plusSlack v22 v23
  have w12 := plusSlack v24 v25
  have w13 := plusSlack v26 v27
  have w14 := plusSlack v28 v29
  have w15 := plusSlack v30 v31
  have w16 := plusSlack v32 v33
  have w17 := plusSlack v34 v35
  have w18 := plusSlack v36 v37
  have w19 := plusSlack v38 v39
  have w20 := plusSlack v40 v41
  have w21 := plusSlack v42 v43
  have w22 := plusSlack v44 v45
  have w23 := plusSlack v46 v47
  have w24 := plusSlack v48 v49
  have w25 := plusSlack v50 v51
  have w26 := plusSlack v52 v53
  have w27 := plusSlack v54 v55
  have w28 := plusSlack v56 v57
  have w29 := plusSlack v58 v59
  have w30 := plusSlack v60 v61
  have w31 := plusSlack v62 v63
  have w32 := plusSlack v64 v65
  have w33 := plusSlack v66 v67
  have w34 := plusSlack v68 v69
  have w35 := plusSlack v70 v71
  have w36 := plusSlack v72 v73
  have w37 := plusSlack v74 v75
  have w38 := plusSlack v76 v77
  have w39 := plusSlack w0 w1
  have w40 := plusSlack w2 w3
  have w41 := plusSlack w4 w5
  have w42 := plusSlack w6 w7
  have w43 := plusSlack w8 w9
  have w44 := plusSlack w10 w11
  have w45 := plusSlack w12 w13
  have w46 := plusSlack w14 w15
  have w47 := plusSlack w16 w17
  have w48 := plusSlack w18 w19
  have w49 := plusSlack w20 w21
  have w50 := plusSlack w22 w23
  have w51 := plusSlack w24 w25
  have w52 := plusSlack w26 w27
  have w53 := plusSlack w28 w29
  have w54 := plusSlack w30 w31
  have w55 := plusSlack w32 w33
  have w56 := plusSlack w34 w35
  have w57 := plusSlack w36 w37
  have w58 := plusSlack w38 v78
  have w59 := plusSlack w39 w40
  have w60 := plusSlack w41 w42
  have w61 := plusSlack w43 w44
  have w62 := plusSlack w45 w46
  have w63 := plusSlack w47 w48
  have w64 := plusSlack w49 w50
  have w65 := plusSlack w51 w52
  have w66 := plusSlack w53 w54
  have w67 := plusSlack w55 w56
  have w68 := plusSlack w57 w58
  have w69 := plusSlack w59 w60
  have w70 := plusSlack w61 w62
  have w71 := plusSlack w63 w64
  have w72 := plusSlack w65 w66
  have w73 := plusSlack w67 w68
  have w74 := plusSlack w69 w70
  have w75 := plusSlack w71 w72
  have w76 := plusSlack w74 w75
  have w77 := plusSlack w76 w73
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48 v49 v50 v51 v52 v53 v54 v55 v56 v57 v58 v59 v60 v61 v62 v63 v64 v65 v66 v67 v68 v69 v70 v71 v72 v73 v74 v75 v76 v77 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 w32 w33 w34 w35 w36 w37 w38 v78 w39 w40 w41 w42 w43 w44 w45 w46 w47 w48 w49 w50 w51 w52 w53 w54 w55 w56 w57 w58 w59 w60 w61 w62 w63 w64 w65 w66 w67 w68 w69 w70 w71 w72 w74 w75 w76 w73
  grind

/-- Tree 4. Row order agrees with trees.json. -/
def rows4 (s : History R) : Prop :=
  (0 ≤ -(s.p 0)) ∧
  (0 ≤ (s.eps) - (s.l 0)) ∧
  (0 ≤ (s.z 0)) ∧
  (0 ≤ (s.v 0)) ∧
  (0 ≤ (s.z 0) - (s.m 0)) ∧
  (0 ≤ (s.p 0) + 6 * (s.eps) - (s.z 0) - (s.p 6) - (s.r 6)) ∧
  (0 ≤ (s.l 0) + (s.eps) + (s.m 0) + (s.r 6) + (s.z 6) - (s.z 0) - (s.theta) - (s.u 6) - (s.v 0) - (s.l 6)) ∧
  (0 ≤ (s.v 6)) ∧
  (0 ≤ (s.u 6)) ∧
  (0 ≤ (s.z 6) - (s.m 6)) ∧
  (0 ≤ 4 * (s.p 6) + 20 * (s.eps) - 4 * (s.z 6) - 5 * (s.p 64) - 5 * (s.r 64)) ∧
  (0 ≤ (s.l 6) + (s.eps) + (s.m 6) + (s.r 64) + (s.z 64) - (s.z 6) - (s.theta) - (s.u 64) - (s.v 6) - (s.l 64)) ∧
  (0 ≤ (s.v 64)) ∧
  (0 ≤ (s.u 64)) ∧
  (0 ≤ 4 * (s.eps) - (s.r 64)) ∧
  (0 ≤ (s.r 64) - (s.d 64)) ∧
  (0 ≤ (s.h 64) - (s.z 64)) ∧
  (0 ≤ (s.z 64) - (s.m 64)) ∧
  (0 ≤ (s.p 64) - (s.z 64) - 3 * (s.h 64)) ∧
  (0 ≤ (s.b) + 4 * (s.eps) + 3 * (s.z 64) + 3 * (s.h 64) + (s.u 6) + (s.v 6) + (s.u 64) + (s.v 64) + (s.r 64) + (s.l 0) + (s.m 0) + 2 * (s.d 6) + 2 * (s.f 6) + 2 * (s.d 64) + (s.f 64) - (s.m 64) - (s.z 0) - (s.v 0) - (s.a)) ∧
  (0 ≤ 3 * (s.p 64) + 9 * (s.eps) - 3 * (s.z 64) - 3 * (s.p 643) - 3 * (s.r 643)) ∧
  (0 ≤ (s.l 64) + (s.eps) + (s.m 64) + (s.r 643) + (s.z 643) - (s.z 64) - (s.theta) - (s.u 643) - (s.v 64) - (s.l 643)) ∧
  (0 ≤ (s.v 643)) ∧
  (0 ≤ (s.u 643)) ∧
  (0 ≤ (s.r 643) - (s.d 643)) ∧
  (0 ≤ (s.z 643) - (s.m 643)) ∧
  (0 ≤ (s.p 643) - (s.z 643) - 2 * (s.h 643)) ∧
  (0 ≤ 2 * (s.p 643) + 4 * (s.eps) - 2 * (s.z 643) - 2 * (s.p 6432) - 2 * (s.r 6432)) ∧
  (0 ≤ (s.l 643) + (s.eps) + (s.m 643) + (s.r 6432) + (s.z 6432) - (s.z 643) - (s.theta) - (s.u 6432) - (s.v 643) - (s.l 6432)) ∧
  (0 ≤ (s.b) + 2 * (s.l 643) + (s.h 643) + (s.eps) + (s.m 643) - (s.z 643) - (s.v 643) - (s.d 6) - (s.f 6) - (s.d 64) - (s.f 64) - (s.d 643) - (s.f 643)) ∧
  (0 ≤ (s.u 6432)) ∧
  (0 ≤ (s.r 6432) - (s.d 6432)) ∧
  (0 ≤ (s.p 6432) - (s.z 6432) - (s.h 6432)) ∧
  (0 ≤ (s.b) + 2 * (s.l 6432) + (s.h 6432) + (s.eps) + (s.m 6432) - (s.z 6432) - (s.v 6432) - (s.d 6) - (s.f 6) - (s.d 64) - (s.f 64) - (s.d 643) - (s.f 643) - (s.d 6432) - (s.f 6432)) ∧
  (0 ≤ (s.b) + 5 * (s.eps) + 3 * (s.z 643) + 3 * (s.h 643) + (s.u 6) + (s.v 6) + (s.u 64) + (s.v 64) + (s.u 643) + (s.v 643) + (s.r 64) + 2 * (s.l 0) + 2 * (s.m 0) + 2 * (s.h 64) + 2 * (s.z 64) + 4 * (s.d 6) + 4 * (s.f 6) + 4 * (s.d 64) + 3 * (s.f 64) + (s.r 643) + 2 * (s.d 643) + (s.f 643) - (s.m 643) - 2 * (s.z 0) - 2 * (s.v 0) - 2 * (s.a)) ∧
  (0 ≤ (s.b) + 4 * (s.eps) + 3 * (s.z 6432) + 3 * (s.h 6432) + (s.u 643) + (s.v 643) + (s.u 6432) + (s.v 6432) + (s.r 6432) + (s.l 64) + (s.m 64) + 2 * (s.d 643) + 2 * (s.f 643) + 2 * (s.d 6432) + (s.f 6432) - (s.m 6432) - (s.z 64) - (s.v 64) - (s.a)) ∧
  (0 ≤ 5 * (s.p 6) + 25 * (s.eps) - 5 * (s.z 6) - 5 * (s.p 65) - 5 * (s.r 65)) ∧
  (0 ≤ (s.l 6) + (s.eps) + (s.m 6) + (s.r 65) + (s.z 65) - (s.z 6) - (s.theta) - (s.u 65) - (s.v 6) - (s.l 65)) ∧
  (0 ≤ (s.v 65)) ∧
  (0 ≤ (s.u 65)) ∧
  (0 ≤ 5 * (s.eps) - (s.r 65)) ∧
  (0 ≤ (s.r 65) - (s.d 65)) ∧
  (0 ≤ (s.h 65) - (s.z 65)) ∧
  (0 ≤ (s.z 65) - (s.m 65)) ∧
  (0 ≤ (s.p 65) - (s.z 65) - 4 * (s.h 65)) ∧
  (0 ≤ 4 * (s.p 65) + 16 * (s.eps) - 4 * (s.z 65) - 4 * (s.p 654) - 4 * (s.r 654)) ∧
  (0 ≤ (s.l 65) + (s.eps) + (s.m 65) + (s.r 654) + (s.z 654) - (s.z 65) - (s.theta) - (s.u 654) - (s.v 65) - (s.l 654)) ∧
  (0 ≤ (s.v 654)) ∧
  (0 ≤ (s.u 654)) ∧
  (0 ≤ 4 * (s.eps) - (s.r 654)) ∧
  (0 ≤ (s.r 654) - (s.d 654)) ∧
  (0 ≤ (s.h 654) - (s.z 654)) ∧
  (0 ≤ (s.z 654) - (s.m 654)) ∧
  (0 ≤ (s.p 654) - (s.z 654) - 3 * (s.h 654)) ∧
  (0 ≤ 2 * (s.p 654) + 6 * (s.eps) - 2 * (s.z 654) - 3 * (s.p 6542) - 3 * (s.r 6542)) ∧
  (0 ≤ (s.l 654) + (s.eps) + (s.m 654) + (s.r 6542) + (s.z 6542) - (s.z 654) - (s.theta) - (s.u 6542) - (s.v 654) - (s.l 6542)) ∧
  (0 ≤ (s.u 6542)) ∧
  (0 ≤ (s.r 6542) - (s.d 6542)) ∧
  (0 ≤ (s.p 6542) - (s.z 6542) - (s.h 6542)) ∧
  (0 ≤ (s.b) + 2 * (s.l 6542) + (s.h 6542) + (s.eps) + (s.m 6542) - (s.z 6542) - (s.v 6542) - (s.d 6) - (s.f 6) - (s.d 65) - (s.f 65) - (s.d 654) - (s.f 654) - (s.d 6542) - (s.f 6542)) ∧
  (0 ≤ (s.b) + 5 * (s.eps) + 3 * (s.z 654) + 3 * (s.h 654) + (s.u 6) + (s.v 6) + (s.u 65) + (s.v 65) + (s.u 654) + (s.v 654) + (s.r 65) + 2 * (s.l 0) + 2 * (s.m 0) + 2 * (s.h 65) + 2 * (s.z 65) + 4 * (s.d 6) + 4 * (s.f 6) + 4 * (s.d 65) + 3 * (s.f 65) + (s.r 654) + 2 * (s.d 654) + (s.f 654) - (s.m 654) - 2 * (s.z 0) - 2 * (s.v 0) - 2 * (s.a)) ∧
  (0 ≤ (s.b) + 5 * (s.eps) + 3 * (s.z 6542) + 3 * (s.h 6542) + (s.u 65) + (s.v 65) + (s.u 654) + (s.v 654) + (s.u 6542) + (s.v 6542) + (s.r 654) + 2 * (s.l 6) + 2 * (s.m 6) + 2 * (s.h 654) + 2 * (s.z 654) + 4 * (s.d 65) + 4 * (s.f 65) + 4 * (s.d 654) + 3 * (s.f 654) + (s.r 6542) + 2 * (s.d 6542) + (s.f 6542) - (s.m 6542) - 2 * (s.z 6) - 2 * (s.v 6) - 2 * (s.a)) ∧
  (0 ≤ 3 * (s.p 654) + 9 * (s.eps) - 3 * (s.z 654) - 3 * (s.p 6543) - 3 * (s.r 6543)) ∧
  (0 ≤ (s.l 654) + (s.eps) + (s.m 654) + (s.r 6543) + (s.z 6543) - (s.z 654) - (s.theta) - (s.u 6543) - (s.v 654) - (s.l 6543)) ∧
  (0 ≤ (s.v 6543)) ∧
  (0 ≤ (s.u 6543)) ∧
  (0 ≤ 3 * (s.eps) - (s.r 6543)) ∧
  (0 ≤ (s.r 6543) - (s.d 6543)) ∧
  (0 ≤ (s.h 6543) - (s.z 6543)) ∧
  (0 ≤ (s.z 6543) - (s.m 6543)) ∧
  (0 ≤ (s.p 6543) - (s.z 6543) - 2 * (s.h 6543)) ∧
  (0 ≤ 2 * (s.p 6543) + 4 * (s.eps) - 2 * (s.z 6543) - 2 * (s.p 65432) - 2 * (s.r 65432)) ∧
  (0 ≤ (s.l 6543) + (s.eps) + (s.m 6543) + (s.r 65432) + (s.z 65432) - (s.z 6543) - (s.theta) - (s.u 65432) - (s.v 6543) - (s.l 65432)) ∧
  (0 ≤ (s.b) + 2 * (s.l 6543) + (s.h 6543) + (s.eps) + (s.m 6543) - (s.z 6543) - (s.v 6543) - (s.d 6) - (s.f 6) - (s.d 65) - (s.f 65) - (s.d 654) - (s.f 654) - (s.d 6543) - (s.f 6543)) ∧
  (0 ≤ (s.u 65432)) ∧
  (0 ≤ (s.r 65432) - (s.d 65432)) ∧
  (0 ≤ (s.p 65432) - (s.z 65432) - (s.h 65432)) ∧
  (0 ≤ (s.b) + 2 * (s.l 65432) + (s.h 65432) + (s.eps) + (s.m 65432) - (s.z 65432) - (s.v 65432) - (s.d 6) - (s.f 6) - (s.d 65) - (s.f 65) - (s.d 654) - (s.f 654) - (s.d 6543) - (s.f 6543) - (s.d 65432) - (s.f 65432)) ∧
  (0 ≤ (s.b) + 5 * (s.eps) + 3 * (s.z 65432) + 3 * (s.h 65432) + (s.u 654) + (s.v 654) + (s.u 6543) + (s.v 6543) + (s.u 65432) + (s.v 65432) + (s.r 6543) + 2 * (s.l 65) + 2 * (s.m 65) + 2 * (s.h 6543) + 2 * (s.z 6543) + 4 * (s.d 654) + 4 * (s.f 654) + 4 * (s.d 6543) + 3 * (s.f 6543) + (s.r 65432) + 2 * (s.d 65432) + (s.f 65432) - (s.m 65432) - 2 * (s.z 65) - 2 * (s.v 65) - 2 * (s.a)) ∧
  (0 ≤ (s.b) + 4 * (s.eps) + 3 * (s.z 65432) + 3 * (s.h 65432) + (s.u 6543) + (s.v 6543) + (s.u 65432) + (s.v 65432) + (s.r 65432) + (s.l 654) + (s.m 654) + 2 * (s.d 6543) + 2 * (s.f 6543) + 2 * (s.d 65432) + (s.f 65432) - (s.m 65432) - (s.z 654) - (s.v 654) - (s.a))

/-- Projection 4 for arbitrary common-prefix assignments meeting its hypotheses. -/
theorem tree4 (s : History R) (h : rows4 s) :
    591975 * s.a + 4853475 * s.theta ≤ 33669675 * s.eps + 947475 * s.b := by
  unfold rows4 at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79⟩
  have v0 := timesSlack 1361475 h0
  have v1 := timesSlack 1617975 h1
  have v2 := timesSlack 1361475 h2
  have v3 := timesSlack 1617975 h3
  have v4 := timesSlack 1617975 h4
  have v5 := timesSlack 1361475 h5
  have v6 := timesSlack 1361475 h6
  have v7 := timesSlack 1177875 h7
  have v8 := timesSlack 1177875 h8
  have v9 := timesSlack 1361475 h9
  have v10 := timesSlack 107010 h10
  have v11 := timesSlack 405900 h11
  have v12 := timesSlack 276750 h12
  have v13 := timesSlack 276750 h13
  have v14 := timesSlack 129150 h14
  have v15 := timesSlack 129150 h15
  have v16 := timesSlack 129150 h16
  have v17 := timesSlack 295200 h17
  have v18 := timesSlack 166050 h18
  have v19 := timesSlack 110700 h19
  have v20 := timesSlack 123000 h20
  have v21 := timesSlack 332100 h21
  have v22 := timesSlack 147600 h22
  have v23 := timesSlack 239850 h23
  have v24 := timesSlack 18450 h24
  have v25 := timesSlack 221400 h25
  have v26 := timesSlack 73800 h26
  have v27 := timesSlack 147600 h27
  have v28 := timesSlack 147600 h28
  have v29 := timesSlack 92250 h29
  have v30 := timesSlack 73800 h30
  have v31 := timesSlack 73800 h31
  have v32 := timesSlack 295200 h32
  have v33 := timesSlack 73800 h33
  have v34 := timesSlack 18450 h34
  have v35 := timesSlack 73800 h35
  have v36 := timesSlack 186687 h36
  have v37 := timesSlack 863775 h37
  have v38 := timesSlack 763425 h38
  have v39 := timesSlack 763425 h39
  have v40 := timesSlack 39240 h40
  have v41 := timesSlack 54450 h41
  have v42 := timesSlack 39240 h42
  have v43 := timesSlack 863775 h43
  have v44 := timesSlack 37035 h44
  have v45 := timesSlack 224100 h45
  have v46 := timesSlack 786375 h46
  have v47 := timesSlack 647325 h47
  have v48 := timesSlack 647325 h48
  have v49 := timesSlack 90675 h49
  have v50 := timesSlack 100350 h50
  have v51 := timesSlack 90675 h51
  have v52 := timesSlack 731925 h52
  have v53 := timesSlack 115275 h53
  have v54 := timesSlack 61200 h54
  have v55 := timesSlack 91800 h55
  have v56 := timesSlack 45900 h56
  have v57 := timesSlack 45900 h57
  have v58 := timesSlack 183600 h58
  have v59 := timesSlack 45900 h59
  have v60 := timesSlack 54450 h60
  have v61 := timesSlack 45900 h61
  have v62 := timesSlack 219575 h62
  have v63 := timesSlack 602100 h63
  have v64 := timesSlack 301050 h64
  have v65 := timesSlack 470925 h65
  have v66 := timesSlack 20775 h66
  have v67 := timesSlack 38700 h67
  have v68 := timesSlack 20775 h68
  have v69 := timesSlack 432225 h69
  have v70 := timesSlack 134025 h70
  have v71 := timesSlack 262350 h71
  have v72 := timesSlack 262350 h72
  have v73 := timesSlack 169875 h73
  have v74 := timesSlack 131175 h74
  have v75 := timesSlack 131175 h75
  have v76 := timesSlack 524700 h76
  have v77 := timesSlack 131175 h77
  have v78 := timesSlack 38700 h78
  have v79 := timesSlack 92475 h79
  have w0 := plusSlack v0 v1
  have w1 := plusSlack v2 v3
  have w2 := plusSlack v4 v5
  have w3 := plusSlack v6 v7
  have w4 := plusSlack v8 v9
  have w5 := plusSlack v10 v11
  have w6 := plusSlack v12 v13
  have w7 := plusSlack v14 v15
  have w8 := plusSlack v16 v17
  have w9 := plusSlack v18 v19
  have w10 := plusSlack v20 v21
  have w11 := plusSlack v22 v23
  have w12 := plusSlack v24 v25
  have w13 := plusSlack v26 v27
  have w14 := plusSlack v28 v29
  have w15 := plusSlack v30 v31
  have w16 := plusSlack v32 v33
  have w17 := plusSlack v34 v35
  have w18 := plusSlack v36 v37
  have w19 := plusSlack v38 v39
  have w20 := plusSlack v40 v41
  have w21 := plusSlack v42 v43
  have w22 := plusSlack v44 v45
  have w23 := plusSlack v46 v47
  have w24 := plusSlack v48 v49
  have w25 := plusSlack v50 v51
  have w26 := plusSlack v52 v53
  have w27 := plusSlack v54 v55
  have w28 := plusSlack v56 v57
  have w29 := plusSlack v58 v59
  have w30 := plusSlack v60 v61
  have w31 := plusSlack v62 v63
  have w32 := plusSlack v64 v65
  have w33 := plusSlack v66 v67
  have w34 := plusSlack v68 v69
  have w35 := plusSlack v70 v71
  have w36 := plusSlack v72 v73
  have w37 := plusSlack v74 v75
  have w38 := plusSlack v76 v77
  have w39 := plusSlack v78 v79
  have w40 := plusSlack w0 w1
  have w41 := plusSlack w2 w3
  have w42 := plusSlack w4 w5
  have w43 := plusSlack w6 w7
  have w44 := plusSlack w8 w9
  have w45 := plusSlack w10 w11
  have w46 := plusSlack w12 w13
  have w47 := plusSlack w14 w15
  have w48 := plusSlack w16 w17
  have w49 := plusSlack w18 w19
  have w50 := plusSlack w20 w21
  have w51 := plusSlack w22 w23
  have w52 := plusSlack w24 w25
  have w53 := plusSlack w26 w27
  have w54 := plusSlack w28 w29
  have w55 := plusSlack w30 w31
  have w56 := plusSlack w32 w33
  have w57 := plusSlack w34 w35
  have w58 := plusSlack w36 w37
  have w59 := plusSlack w38 w39
  have w60 := plusSlack w40 w41
  have w61 := plusSlack w42 w43
  have w62 := plusSlack w44 w45
  have w63 := plusSlack w46 w47
  have w64 := plusSlack w48 w49
  have w65 := plusSlack w50 w51
  have w66 := plusSlack w52 w53
  have w67 := plusSlack w54 w55
  have w68 := plusSlack w56 w57
  have w69 := plusSlack w58 w59
  have w70 := plusSlack w60 w61
  have w71 := plusSlack w62 w63
  have w72 := plusSlack w64 w65
  have w73 := plusSlack w66 w67
  have w74 := plusSlack w68 w69
  have w75 := plusSlack w70 w71
  have w76 := plusSlack w72 w73
  have w77 := plusSlack w75 w76
  have w78 := plusSlack w77 w74
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78 h79 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48 v49 v50 v51 v52 v53 v54 v55 v56 v57 v58 v59 v60 v61 v62 v63 v64 v65 v66 v67 v68 v69 v70 v71 v72 v73 v74 v75 v76 v77 v78 v79 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 w32 w33 w34 w35 w36 w37 w38 w39 w40 w41 w42 w43 w44 w45 w46 w47 w48 w49 w50 w51 w52 w53 w54 w55 w56 w57 w58 w59 w60 w61 w62 w63 w64 w65 w66 w67 w68 w69 w70 w71 w72 w73 w75 w76 w77 w74
  grind

/-- Tree 5. Row order agrees with trees.json. -/
def rows5 (s : History R) : Prop :=
  (0 ≤ -(s.p 0)) ∧
  (0 ≤ (s.eps) - (s.l 0)) ∧
  (0 ≤ (s.z 0)) ∧
  (0 ≤ (s.v 0)) ∧
  (0 ≤ (s.z 0) - (s.m 0)) ∧
  (0 ≤ (s.p 0) + 6 * (s.eps) - (s.z 0) - (s.p 6) - (s.r 6)) ∧
  (0 ≤ (s.l 0) + (s.eps) + (s.m 0) + (s.r 6) + (s.z 6) - (s.z 0) - (s.theta) - (s.u 6) - (s.v 0) - (s.l 6)) ∧
  (0 ≤ (s.v 6)) ∧
  (0 ≤ (s.u 6)) ∧
  (0 ≤ (s.z 6) - (s.m 6)) ∧
  (0 ≤ (s.z 6) + (s.r 6) - (s.eps)) ∧
  (0 ≤ 5 * (s.p 6) + 25 * (s.eps) - 5 * (s.z 6) - 5 * (s.p 65) - 5 * (s.r 65)) ∧
  (0 ≤ (s.l 6) + (s.eps) + (s.m 6) + (s.r 65) + (s.z 65) - (s.z 6) - (s.theta) - (s.u 65) - (s.v 6) - (s.l 65)) ∧
  (0 ≤ (s.v 65)) ∧
  (0 ≤ (s.u 65)) ∧
  (0 ≤ 5 * (s.eps) - (s.r 65)) ∧
  (0 ≤ (s.r 65) - (s.d 65)) ∧
  (0 ≤ (s.h 65) - (s.z 65)) ∧
  (0 ≤ (s.z 65) - (s.m 65)) ∧
  (0 ≤ (s.p 65) - (s.z 65) - 4 * (s.h 65)) ∧
  (0 ≤ 4 * (s.p 65) + 16 * (s.eps) - 4 * (s.z 65) - 4 * (s.p 654) - 4 * (s.r 654)) ∧
  (0 ≤ (s.l 65) + (s.eps) + (s.m 65) + (s.r 654) + (s.z 654) - (s.z 65) - (s.theta) - (s.u 654) - (s.v 65) - (s.l 654)) ∧
  (0 ≤ (s.v 654)) ∧
  (0 ≤ (s.u 654)) ∧
  (0 ≤ 4 * (s.eps) - (s.r 654)) ∧
  (0 ≤ (s.r 654) - (s.d 654)) ∧
  (0 ≤ (s.h 654) - (s.z 654)) ∧
  (0 ≤ (s.z 654) - (s.m 654)) ∧
  (0 ≤ (s.p 654) - (s.z 654) - 3 * (s.h 654)) ∧
  (0 ≤ 2 * (s.p 654) + 6 * (s.eps) - 2 * (s.z 654) - 3 * (s.p 6542) - 3 * (s.r 6542)) ∧
  (0 ≤ (s.l 654) + (s.eps) + (s.m 654) + (s.r 6542) + (s.z 6542) - (s.z 654) - (s.theta) - (s.u 6542) - (s.v 654) - (s.l 6542)) ∧
  (0 ≤ (s.u 6542)) ∧
  (0 ≤ (s.r 6542) - (s.d 6542)) ∧
  (0 ≤ (s.p 6542) - (s.z 6542) - (s.h 6542)) ∧
  (0 ≤ (s.b) + 2 * (s.l 6542) + (s.h 6542) + (s.eps) + (s.m 6542) - (s.z 6542) - (s.v 6542) - (s.d 6) - (s.f 6) - (s.d 65) - (s.f 65) - (s.d 654) - (s.f 654) - (s.d 6542) - (s.f 6542)) ∧
  (0 ≤ (s.b) + 5 * (s.eps) + 3 * (s.z 654) + 3 * (s.h 654) + (s.u 6) + (s.v 6) + (s.u 65) + (s.v 65) + (s.u 654) + (s.v 654) + (s.r 65) + 2 * (s.l 0) + 2 * (s.m 0) + 2 * (s.h 65) + 2 * (s.z 65) + 4 * (s.d 6) + 4 * (s.f 6) + 4 * (s.d 65) + 3 * (s.f 65) + (s.r 654) + 2 * (s.d 654) + (s.f 654) - (s.m 654) - 2 * (s.z 0) - 2 * (s.v 0) - 2 * (s.a)) ∧
  (0 ≤ (s.b) + 5 * (s.eps) + 3 * (s.z 6542) + 3 * (s.h 6542) + (s.u 65) + (s.v 65) + (s.u 654) + (s.v 654) + (s.u 6542) + (s.v 6542) + (s.r 654) + 2 * (s.l 6) + 2 * (s.m 6) + 2 * (s.h 654) + 2 * (s.z 654) + 4 * (s.d 65) + 4 * (s.f 65) + 4 * (s.d 654) + 3 * (s.f 654) + (s.r 6542) + 2 * (s.d 6542) + (s.f 6542) - (s.m 6542) - 2 * (s.z 6) - 2 * (s.v 6) - 2 * (s.a)) ∧
  (0 ≤ 3 * (s.p 654) + 9 * (s.eps) - 3 * (s.z 654) - 3 * (s.p 6543) - 3 * (s.r 6543)) ∧
  (0 ≤ (s.l 654) + (s.eps) + (s.m 654) + (s.r 6543) + (s.z 6543) - (s.z 654) - (s.theta) - (s.u 6543) - (s.v 654) - (s.l 6543)) ∧
  (0 ≤ (s.v 6543)) ∧
  (0 ≤ (s.u 6543)) ∧
  (0 ≤ 3 * (s.eps) - (s.r 6543)) ∧
  (0 ≤ (s.r 6543) - (s.d 6543)) ∧
  (0 ≤ (s.h 6543) - (s.z 6543)) ∧
  (0 ≤ (s.z 6543) - (s.m 6543)) ∧
  (0 ≤ (s.p 6543) - (s.z 6543) - 2 * (s.h 6543)) ∧
  (0 ≤ 2 * (s.p 6543) + 4 * (s.eps) - 2 * (s.z 6543) - 2 * (s.p 65432) - 2 * (s.r 65432)) ∧
  (0 ≤ (s.l 6543) + (s.eps) + (s.m 6543) + (s.r 65432) + (s.z 65432) - (s.z 6543) - (s.theta) - (s.u 65432) - (s.v 6543) - (s.l 65432)) ∧
  (0 ≤ (s.b) + 2 * (s.l 6543) + (s.h 6543) + (s.eps) + (s.m 6543) - (s.z 6543) - (s.v 6543) - (s.d 6) - (s.f 6) - (s.d 65) - (s.f 65) - (s.d 654) - (s.f 654) - (s.d 6543) - (s.f 6543)) ∧
  (0 ≤ (s.u 65432)) ∧
  (0 ≤ (s.r 65432) - (s.d 65432)) ∧
  (0 ≤ (s.p 65432) - (s.z 65432) - (s.h 65432)) ∧
  (0 ≤ (s.b) + 2 * (s.l 65432) + (s.h 65432) + (s.eps) + (s.m 65432) - (s.z 65432) - (s.v 65432) - (s.d 6) - (s.f 6) - (s.d 65) - (s.f 65) - (s.d 654) - (s.f 654) - (s.d 6543) - (s.f 6543) - (s.d 65432) - (s.f 65432)) ∧
  (0 ≤ (s.b) + 5 * (s.eps) + 3 * (s.z 65432) + 3 * (s.h 65432) + (s.u 654) + (s.v 654) + (s.u 6543) + (s.v 6543) + (s.u 65432) + (s.v 65432) + (s.r 6543) + 2 * (s.l 65) + 2 * (s.m 65) + 2 * (s.h 6543) + 2 * (s.z 6543) + 4 * (s.d 654) + 4 * (s.f 654) + 4 * (s.d 6543) + 3 * (s.f 6543) + (s.r 65432) + 2 * (s.d 65432) + (s.f 65432) - (s.m 65432) - 2 * (s.z 65) - 2 * (s.v 65) - 2 * (s.a)) ∧
  (0 ≤ (s.b) + 4 * (s.eps) + 3 * (s.z 65432) + 3 * (s.h 65432) + (s.u 6543) + (s.v 6543) + (s.u 65432) + (s.v 65432) + (s.r 65432) + (s.l 654) + (s.m 654) + 2 * (s.d 6543) + 2 * (s.f 6543) + 2 * (s.d 65432) + (s.f 65432) - (s.m 65432) - (s.z 654) - (s.v 654) - (s.a))

/-- Projection 5 for arbitrary common-prefix assignments meeting its hypotheses. -/
theorem tree5 (s : History R) (h : rows5 s) :
    89400 * s.a + 787800 * s.theta ≤ 5470200 * s.eps + 131400 * s.b := by
  unfold rows5 at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54⟩
  have v0 := timesSlack 214440 h0
  have v1 := timesSlack 243000 h1
  have v2 := timesSlack 214440 h2
  have v3 := timesSlack 243000 h3
  have v4 := timesSlack 243000 h4
  have v5 := timesSlack 214440 h5
  have v6 := timesSlack 204600 h6
  have v7 := timesSlack 185400 h7
  have v8 := timesSlack 185400 h8
  have v9 := timesSlack 204600 h9
  have v10 := timesSlack 9840 h10
  have v11 := timesSlack 42888 h11
  have v12 := timesSlack 195000 h12
  have v13 := timesSlack 171000 h13
  have v14 := timesSlack 171000 h14
  have v15 := timesSlack 18960 h15
  have v16 := timesSlack 19200 h16
  have v17 := timesSlack 18960 h17
  have v18 := timesSlack 195000 h18
  have v19 := timesSlack 14340 h19
  have v20 := timesSlack 50025 h20
  have v21 := timesSlack 173400 h21
  have v22 := timesSlack 138600 h22
  have v23 := timesSlack 138600 h23
  have v24 := timesSlack 21300 h24
  have v25 := timesSlack 24000 h25
  have v26 := timesSlack 21300 h26
  have v27 := timesSlack 154200 h27
  have v28 := timesSlack 29500 h28
  have v29 := timesSlack 6400 h29
  have v30 := timesSlack 9600 h30
  have v31 := timesSlack 4800 h31
  have v32 := timesSlack 4800 h32
  have v33 := timesSlack 19200 h33
  have v34 := timesSlack 4800 h34
  have v35 := timesSlack 19200 h35
  have v36 := timesSlack 4800 h36
  have v37 := timesSlack 52600 h37
  have v38 := timesSlack 144000 h38
  have v39 := timesSlack 72000 h39
  have v40 := timesSlack 113400 h40
  have v41 := timesSlack 7800 h41
  have v42 := timesSlack 10800 h42
  have v43 := timesSlack 7800 h43
  have v44 := timesSlack 102600 h44
  have v45 := timesSlack 35400 h45
  have v46 := timesSlack 61200 h46
  have v47 := timesSlack 61200 h47
  have v48 := timesSlack 41400 h48
  have v49 := timesSlack 30600 h49
  have v50 := timesSlack 30600 h50
  have v51 := timesSlack 122400 h51
  have v52 := timesSlack 30600 h52
  have v53 := timesSlack 10800 h53
  have v54 := timesSlack 19800 h54
  have w0 := plusSlack v0 v1
  have w1 := plusSlack v2 v3
  have w2 := plusSlack v4 v5
  have w3 := plusSlack v6 v7
  have w4 := plusSlack v8 v9
  have w5 := plusSlack v10 v11
  have w6 := plusSlack v12 v13
  have w7 := plusSlack v14 v15
  have w8 := plusSlack v16 v17
  have w9 := plusSlack v18 v19
  have w10 := plusSlack v20 v21
  have w11 := plusSlack v22 v23
  have w12 := plusSlack v24 v25
  have w13 := plusSlack v26 v27
  have w14 := plusSlack v28 v29
  have w15 := plusSlack v30 v31
  have w16 := plusSlack v32 v33
  have w17 := plusSlack v34 v35
  have w18 := plusSlack v36 v37
  have w19 := plusSlack v38 v39
  have w20 := plusSlack v40 v41
  have w21 := plusSlack v42 v43
  have w22 := plusSlack v44 v45
  have w23 := plusSlack v46 v47
  have w24 := plusSlack v48 v49
  have w25 := plusSlack v50 v51
  have w26 := plusSlack v52 v53
  have w27 := plusSlack w0 w1
  have w28 := plusSlack w2 w3
  have w29 := plusSlack w4 w5
  have w30 := plusSlack w6 w7
  have w31 := plusSlack w8 w9
  have w32 := plusSlack w10 w11
  have w33 := plusSlack w12 w13
  have w34 := plusSlack w14 w15
  have w35 := plusSlack w16 w17
  have w36 := plusSlack w18 w19
  have w37 := plusSlack w20 w21
  have w38 := plusSlack w22 w23
  have w39 := plusSlack w24 w25
  have w40 := plusSlack w26 v54
  have w41 := plusSlack w27 w28
  have w42 := plusSlack w29 w30
  have w43 := plusSlack w31 w32
  have w44 := plusSlack w33 w34
  have w45 := plusSlack w35 w36
  have w46 := plusSlack w37 w38
  have w47 := plusSlack w39 w40
  have w48 := plusSlack w41 w42
  have w49 := plusSlack w43 w44
  have w50 := plusSlack w45 w46
  have w51 := plusSlack w48 w49
  have w52 := plusSlack w50 w47
  have w53 := plusSlack w51 w52
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48 v49 v50 v51 v52 v53 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 v54 w27 w28 w29 w30 w31 w32 w33 w34 w35 w36 w37 w38 w39 w40 w41 w42 w43 w44 w45 w46 w48 w49 w50 w47 w51 w52
  grind

/-- Tree 6. Row order agrees with trees.json. -/
def rows6 (s : History R) : Prop :=
  (0 ≤ -(s.p 0)) ∧
  (0 ≤ (s.eps) - (s.l 0)) ∧
  (0 ≤ (s.z 0)) ∧
  (0 ≤ (s.v 0)) ∧
  (0 ≤ (s.z 0) - (s.m 0)) ∧
  (0 ≤ (s.p 0) + 8 * (s.eps) - (s.z 0) - (s.p 8) - (s.r 8)) ∧
  (0 ≤ (s.l 0) + (s.eps) + (s.m 0) + (s.r 8) + (s.z 8) - (s.z 0) - (s.theta) - (s.u 8) - (s.v 0) - (s.l 8)) ∧
  (0 ≤ (s.m 8)) ∧
  (0 ≤ (s.v 8)) ∧
  (0 ≤ (s.u 8)) ∧
  (0 ≤ (s.h 8) - (s.z 8)) ∧
  (0 ≤ (s.z 8) - (s.m 8)) ∧
  (0 ≤ (s.p 8) - (s.z 8) - 7 * (s.h 8)) ∧
  (0 ≤ 7 * (s.p 8) + 49 * (s.eps) - 7 * (s.z 8) - 7 * (s.p 87) - 7 * (s.r 87)) ∧
  (0 ≤ (s.l 8) + (s.eps) + (s.m 8) + (s.r 87) + (s.z 87) - (s.z 8) - (s.theta) - (s.u 87) - (s.v 8) - (s.l 87)) ∧
  (0 ≤ (s.v 87)) ∧
  (0 ≤ (s.u 87)) ∧
  (0 ≤ 7 * (s.eps) - (s.r 87)) ∧
  (0 ≤ (s.r 87) - (s.d 87)) ∧
  (0 ≤ (s.h 87) - (s.z 87)) ∧
  (0 ≤ (s.z 87) - (s.m 87)) ∧
  (0 ≤ (s.p 87) - (s.z 87) - 6 * (s.h 87)) ∧
  (0 ≤ 6 * (s.p 87) + 36 * (s.eps) - 6 * (s.z 87) - 6 * (s.p 876) - 6 * (s.r 876)) ∧
  (0 ≤ (s.l 87) + (s.eps) + (s.m 87) + (s.r 876) + (s.z 876) - (s.z 87) - (s.theta) - (s.u 876) - (s.v 87) - (s.l 876)) ∧
  (0 ≤ (s.v 876)) ∧
  (0 ≤ (s.u 876)) ∧
  (0 ≤ 6 * (s.eps) - (s.r 876)) ∧
  (0 ≤ (s.r 876) - (s.d 876)) ∧
  (0 ≤ (s.h 876) - (s.z 876)) ∧
  (0 ≤ (s.z 876) - (s.m 876)) ∧
  (0 ≤ (s.p 876) - (s.z 876) - 5 * (s.h 876)) ∧
  (0 ≤ (s.b) + 5 * (s.eps) + 3 * (s.z 876) + 3 * (s.h 876) + (s.u 8) + (s.v 8) + (s.u 87) + (s.v 87) + (s.u 876) + (s.v 876) + (s.r 87) + 2 * (s.l 0) + 2 * (s.m 0) + 2 * (s.h 87) + 2 * (s.z 87) + 4 * (s.d 8) + 4 * (s.f 8) + 4 * (s.d 87) + 3 * (s.f 87) + (s.r 876) + 2 * (s.d 876) + (s.f 876) - (s.m 876) - 2 * (s.z 0) - 2 * (s.v 0) - 2 * (s.a)) ∧
  (0 ≤ 5 * (s.p 876) + 25 * (s.eps) - 5 * (s.z 876) - 5 * (s.p 8765) - 5 * (s.r 8765)) ∧
  (0 ≤ (s.l 876) + (s.eps) + (s.m 876) + (s.r 8765) + (s.z 8765) - (s.z 876) - (s.theta) - (s.u 8765) - (s.v 876) - (s.l 8765)) ∧
  (0 ≤ (s.v 8765)) ∧
  (0 ≤ (s.u 8765)) ∧
  (0 ≤ 5 * (s.eps) - (s.r 8765)) ∧
  (0 ≤ (s.r 8765) - (s.d 8765)) ∧
  (0 ≤ (s.h 8765) - (s.z 8765)) ∧
  (0 ≤ (s.z 8765) - (s.m 8765)) ∧
  (0 ≤ (s.p 8765) - (s.z 8765) - 4 * (s.h 8765)) ∧
  (0 ≤ (s.b) + 5 * (s.eps) + 3 * (s.z 8765) + 3 * (s.h 8765) + (s.u 87) + (s.v 87) + (s.u 876) + (s.v 876) + (s.u 8765) + (s.v 8765) + (s.r 876) + 2 * (s.l 8) + 2 * (s.m 8) + 2 * (s.h 876) + 2 * (s.z 876) + 4 * (s.d 87) + 4 * (s.f 87) + 4 * (s.d 876) + 3 * (s.f 876) + (s.r 8765) + 2 * (s.d 8765) + (s.f 8765) - (s.m 8765) - 2 * (s.z 8) - 2 * (s.v 8) - 2 * (s.a)) ∧
  (0 ≤ 4 * (s.p 8765) + 16 * (s.eps) - 4 * (s.z 8765) - 4 * (s.p 87654) - 4 * (s.r 87654)) ∧
  (0 ≤ (s.l 8765) + (s.eps) + (s.m 8765) + (s.r 87654) + (s.z 87654) - (s.z 8765) - (s.theta) - (s.u 87654) - (s.v 8765) - (s.l 87654)) ∧
  (0 ≤ (s.v 87654)) ∧
  (0 ≤ (s.u 87654)) ∧
  (0 ≤ 4 * (s.eps) - (s.r 87654)) ∧
  (0 ≤ (s.r 87654) - (s.d 87654)) ∧
  (0 ≤ (s.h 87654) - (s.z 87654)) ∧
  (0 ≤ (s.z 87654) - (s.m 87654)) ∧
  (0 ≤ (s.p 87654) - (s.z 87654) - 3 * (s.h 87654)) ∧
  (0 ≤ 2 * (s.p 87654) + 6 * (s.eps) - 2 * (s.z 87654) - 3 * (s.p 876542) - 3 * (s.r 876542)) ∧
  (0 ≤ (s.l 87654) + (s.eps) + (s.m 87654) + (s.r 876542) + (s.z 876542) - (s.z 87654) - (s.theta) - (s.u 876542) - (s.v 87654) - (s.l 876542)) ∧
  (0 ≤ (s.u 876542)) ∧
  (0 ≤ (s.r 876542) - (s.d 876542)) ∧
  (0 ≤ (s.p 876542) - (s.z 876542) - (s.h 876542)) ∧
  (0 ≤ (s.b) + 2 * (s.l 876542) + (s.h 876542) + (s.eps) + (s.m 876542) - (s.z 876542) - (s.v 876542) - (s.d 8) - (s.f 8) - (s.d 87) - (s.f 87) - (s.d 876) - (s.f 876) - (s.d 8765) - (s.f 8765) - (s.d 87654) - (s.f 87654) - (s.d 876542) - (s.f 876542)) ∧
  (0 ≤ (s.b) + 5 * (s.eps) + 3 * (s.z 87654) + 3 * (s.h 87654) + (s.u 876) + (s.v 876) + (s.u 8765) + (s.v 8765) + (s.u 87654) + (s.v 87654) + (s.r 8765) + 2 * (s.l 87) + 2 * (s.m 87) + 2 * (s.h 8765) + 2 * (s.z 8765) + 4 * (s.d 876) + 4 * (s.f 876) + 4 * (s.d 8765) + 3 * (s.f 8765) + (s.r 87654) + 2 * (s.d 87654) + (s.f 87654) - (s.m 87654) - 2 * (s.z 87) - 2 * (s.v 87) - 2 * (s.a)) ∧
  (0 ≤ (s.b) + 5 * (s.eps) + 3 * (s.z 876542) + 3 * (s.h 876542) + (s.u 8765) + (s.v 8765) + (s.u 87654) + (s.v 87654) + (s.u 876542) + (s.v 876542) + (s.r 87654) + 2 * (s.l 876) + 2 * (s.m 876) + 2 * (s.h 87654) + 2 * (s.z 87654) + 4 * (s.d 8765) + 4 * (s.f 8765) + 4 * (s.d 87654) + 3 * (s.f 87654) + (s.r 876542) + 2 * (s.d 876542) + (s.f 876542) - (s.m 876542) - 2 * (s.z 876) - 2 * (s.v 876) - 2 * (s.a)) ∧
  (0 ≤ 3 * (s.p 87654) + 9 * (s.eps) - 3 * (s.z 87654) - 3 * (s.p 876543) - 3 * (s.r 876543)) ∧
  (0 ≤ (s.l 87654) + (s.eps) + (s.m 87654) + (s.r 876543) + (s.z 876543) - (s.z 87654) - (s.theta) - (s.u 876543) - (s.v 87654) - (s.l 876543)) ∧
  (0 ≤ (s.v 876543)) ∧
  (0 ≤ (s.u 876543)) ∧
  (0 ≤ 3 * (s.eps) - (s.r 876543)) ∧
  (0 ≤ (s.r 876543) - (s.d 876543)) ∧
  (0 ≤ (s.h 876543) - (s.z 876543)) ∧
  (0 ≤ (s.z 876543) - (s.m 876543)) ∧
  (0 ≤ (s.p 876543) - (s.z 876543) - 2 * (s.h 876543)) ∧
  (0 ≤ 2 * (s.p 876543) + 4 * (s.eps) - 2 * (s.z 876543) - 2 * (s.p 8765432) - 2 * (s.r 8765432)) ∧
  (0 ≤ (s.l 876543) + (s.eps) + (s.m 876543) + (s.r 8765432) + (s.z 8765432) - (s.z 876543) - (s.theta) - (s.u 8765432) - (s.v 876543) - (s.l 8765432)) ∧
  (0 ≤ (s.b) + 2 * (s.l 876543) + (s.h 876543) + (s.eps) + (s.m 876543) - (s.z 876543) - (s.v 876543) - (s.d 8) - (s.f 8) - (s.d 87) - (s.f 87) - (s.d 876) - (s.f 876) - (s.d 8765) - (s.f 8765) - (s.d 87654) - (s.f 87654) - (s.d 876543) - (s.f 876543)) ∧
  (0 ≤ (s.u 8765432)) ∧
  (0 ≤ (s.r 8765432) - (s.d 8765432)) ∧
  (0 ≤ (s.p 8765432) - (s.z 8765432) - (s.h 8765432)) ∧
  (0 ≤ (s.b) + 2 * (s.l 8765432) + (s.h 8765432) + (s.eps) + (s.m 8765432) - (s.z 8765432) - (s.v 8765432) - (s.d 8) - (s.f 8) - (s.d 87) - (s.f 87) - (s.d 876) - (s.f 876) - (s.d 8765) - (s.f 8765) - (s.d 87654) - (s.f 87654) - (s.d 876543) - (s.f 876543) - (s.d 8765432) - (s.f 8765432)) ∧
  (0 ≤ (s.b) + 5 * (s.eps) + 3 * (s.z 8765432) + 3 * (s.h 8765432) + (s.u 87654) + (s.v 87654) + (s.u 876543) + (s.v 876543) + (s.u 8765432) + (s.v 8765432) + (s.r 876543) + 2 * (s.l 8765) + 2 * (s.m 8765) + 2 * (s.h 876543) + 2 * (s.z 876543) + 4 * (s.d 87654) + 4 * (s.f 87654) + 4 * (s.d 876543) + 3 * (s.f 876543) + (s.r 8765432) + 2 * (s.d 8765432) + (s.f 8765432) - (s.m 8765432) - 2 * (s.z 8765) - 2 * (s.v 8765) - 2 * (s.a)) ∧
  (0 ≤ (s.b) + 4 * (s.eps) + 3 * (s.z 8765432) + 3 * (s.h 8765432) + (s.u 876543) + (s.v 876543) + (s.u 8765432) + (s.v 8765432) + (s.r 8765432) + (s.l 87654) + (s.m 87654) + 2 * (s.d 876543) + 2 * (s.f 876543) + 2 * (s.d 8765432) + (s.f 8765432) - (s.m 8765432) - (s.z 87654) - (s.v 87654) - (s.a))

/-- Projection 6 for arbitrary common-prefix assignments meeting its hypotheses. -/
theorem tree6 (s : History R) (h : rows6 s) :
    42802200 * s.a + 424506600 * s.theta ≤ 3395548800 * s.eps + 50538600 * s.b := by
  unfold rows6 at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76⟩
  have v0 := timesSlack 81509400 h0
  have v1 := timesSlack 94411800 h1
  have v2 := timesSlack 81509400 h2
  have v3 := timesSlack 94411800 h3
  have v4 := timesSlack 94411800 h4
  have v5 := timesSlack 81509400 h5
  have v6 := timesSlack 81509400 h6
  have v7 := timesSlack 5821200 h7
  have v8 := timesSlack 75058200 h8
  have v9 := timesSlack 75058200 h9
  have v10 := timesSlack 5821200 h10
  have v11 := timesSlack 87330600 h11
  have v12 := timesSlack 831600 h12
  have v13 := timesSlack 11525400 h13
  have v14 := timesSlack 78283800 h14
  have v15 := timesSlack 70219800 h15
  have v16 := timesSlack 70219800 h16
  have v17 := timesSlack 10508400 h17
  have v18 := timesSlack 6451200 h18
  have v19 := timesSlack 10508400 h19
  have v20 := timesSlack 78283800 h20
  have v21 := timesSlack 3901800 h21
  have v22 := timesSlack 12796000 h22
  have v23 := timesSlack 71026200 h23
  have v24 := timesSlack 59333400 h24
  have v25 := timesSlack 59333400 h25
  have v26 := timesSlack 10378200 h26
  have v27 := timesSlack 8064000 h27
  have v28 := timesSlack 10378200 h28
  have v29 := timesSlack 64575000 h29
  have v30 := timesSlack 6591480 h30
  have v31 := timesSlack 6451200 h31
  have v32 := timesSlack 14036904 h32
  have v33 := timesSlack 64373400 h33
  have v34 := timesSlack 55805400 h34
  have v35 := timesSlack 55805400 h35
  have v36 := timesSlack 4672080 h36
  have v37 := timesSlack 5241600 h37
  have v38 := timesSlack 4672080 h38
  have v39 := timesSlack 62760600 h39
  have v40 := timesSlack 4192020 h40
  have v41 := timesSlack 1612800 h41
  have v42 := timesSlack 16498125 h42
  have v43 := timesSlack 58275000 h43
  have v44 := timesSlack 48270600 h44
  have v45 := timesSlack 48270600 h45
  have v46 := timesSlack 6192900 h46
  have v47 := timesSlack 6955200 h47
  have v48 := timesSlack 6192900 h48
  have v49 := timesSlack 54646200 h49
  have v50 := timesSlack 7910700 h50
  have v51 := timesSlack 4435200 h51
  have v52 := timesSlack 6652800 h52
  have v53 := timesSlack 3326400 h53
  have v54 := timesSlack 3326400 h54
  have v55 := timesSlack 13305600 h55
  have v56 := timesSlack 3326400 h56
  have v57 := timesSlack 3628800 h57
  have v58 := timesSlack 3326400 h58
  have v59 := timesSlack 16403800 h59
  have v60 := timesSlack 44956800 h60
  have v61 := timesSlack 22478400 h61
  have v62 := timesSlack 35242200 h62
  have v63 := timesSlack 1843800 h63
  have v64 := timesSlack 3049200 h64
  have v65 := timesSlack 1843800 h65
  have v66 := timesSlack 32193000 h66
  have v67 := timesSlack 10353000 h67
  have v68 := timesSlack 19429200 h68
  have v69 := timesSlack 19429200 h69
  have v70 := timesSlack 12763800 h70
  have v71 := timesSlack 9714600 h71
  have v72 := timesSlack 9714600 h72
  have v73 := timesSlack 38858400 h73
  have v74 := timesSlack 9714600 h74
  have v75 := timesSlack 3049200 h75
  have v76 := timesSlack 6665400 h76
  have w0 := plusSlack v0 v1
  have w1 := plusSlack v2 v3
  have w2 := plusSlack v4 v5
  have w3 := plusSlack v6 v7
  have w4 := plusSlack v8 v9
  have w5 := plusSlack v10 v11
  have w6 := plusSlack v12 v13
  have w7 := plusSlack v14 v15
  have w8 := plusSlack v16 v17
  have w9 := plusSlack v18 v19
  have w10 := plusSlack v20 v21
  have w11 := plusSlack v22 v23
  have w12 := plusSlack v24 v25
  have w13 := plusSlack v26 v27
  have w14 := plusSlack v28 v29
  have w15 := plusSlack v30 v31
  have w16 := plusSlack v32 v33
  have w17 := plusSlack v34 v35
  have w18 := plusSlack v36 v37
  have w19 := plusSlack v38 v39
  have w20 := plusSlack v40 v41
  have w21 := plusSlack v42 v43
  have w22 := plusSlack v44 v45
  have w23 := plusSlack v46 v47
  have w24 := plusSlack v48 v49
  have w25 := plusSlack v50 v51
  have w26 := plusSlack v52 v53
  have w27 := plusSlack v54 v55
  have w28 := plusSlack v56 v57
  have w29 := plusSlack v58 v59
  have w30 := plusSlack v60 v61
  have w31 := plusSlack v62 v63
  have w32 := plusSlack v64 v65
  have w33 := plusSlack v66 v67
  have w34 := plusSlack v68 v69
  have w35 := plusSlack v70 v71
  have w36 := plusSlack v72 v73
  have w37 := plusSlack v74 v75
  have w38 := plusSlack w0 w1
  have w39 := plusSlack w2 w3
  have w40 := plusSlack w4 w5
  have w41 := plusSlack w6 w7
  have w42 := plusSlack w8 w9
  have w43 := plusSlack w10 w11
  have w44 := plusSlack w12 w13
  have w45 := plusSlack w14 w15
  have w46 := plusSlack w16 w17
  have w47 := plusSlack w18 w19
  have w48 := plusSlack w20 w21
  have w49 := plusSlack w22 w23
  have w50 := plusSlack w24 w25
  have w51 := plusSlack w26 w27
  have w52 := plusSlack w28 w29
  have w53 := plusSlack w30 w31
  have w54 := plusSlack w32 w33
  have w55 := plusSlack w34 w35
  have w56 := plusSlack w36 w37
  have w57 := plusSlack w38 w39
  have w58 := plusSlack w40 w41
  have w59 := plusSlack w42 w43
  have w60 := plusSlack w44 w45
  have w61 := plusSlack w46 w47
  have w62 := plusSlack w48 w49
  have w63 := plusSlack w50 w51
  have w64 := plusSlack w52 w53
  have w65 := plusSlack w54 w55
  have w66 := plusSlack w56 v76
  have w67 := plusSlack w57 w58
  have w68 := plusSlack w59 w60
  have w69 := plusSlack w61 w62
  have w70 := plusSlack w63 w64
  have w71 := plusSlack w65 w66
  have w72 := plusSlack w67 w68
  have w73 := plusSlack w69 w70
  have w74 := plusSlack w72 w73
  have w75 := plusSlack w74 w71
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48 v49 v50 v51 v52 v53 v54 v55 v56 v57 v58 v59 v60 v61 v62 v63 v64 v65 v66 v67 v68 v69 v70 v71 v72 v73 v74 v75 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 w32 w33 w34 w35 w36 w37 w38 w39 w40 w41 w42 w43 w44 w45 w46 w47 w48 w49 w50 w51 w52 w53 w54 w55 w56 v76 w57 w58 w59 w60 w61 w62 w63 w64 w65 w66 w67 w68 w69 w70 w72 w73 w74 w71
  grind

end Ingleton
