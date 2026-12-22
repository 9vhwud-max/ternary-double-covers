import Ternary.DawnBins

namespace Ternary.DawnMix
open Lower Chart
variable {d : Nat} {A S M : List (Box (d+3))}
set_option maxHeartbeats 1500000

theorem lineSix (h : Mixed (A++S) M) (i j : Letter) (t : Point d) :
    tally (bins A line i j) t + tally (bins S line i j) t +
      2*tally (bins M line i j) t = 6 := by
  have e (k : Letter) : tally A (i,j,k,t) + tally S (i,j,k,t) + 2*tally M (i,j,k,t) = 2 := by
    rw [←Cycle.count_join A S (i,j,k,t)];exact h _
  simp only [lineTally,tri]
  have := e 0;have := e 1;have := e 2
  omega

private theorem flat (f : Letter → Nat) (a : tri f = 6) (b : ∀ i, 2 ≤ f i) :
    ∀ i, f i = 2 := by
  have := b 0;have := b 1;have := b 2
  unfold tri at a
  intro i;rcases (show i=0 ∨ i=1 ∨ i=2 by revert i;decide) with rfl|rfl|rfl <;> omega

theorem balance (h : Mixed (A++S) M) (p : Pairs A) (q : Six A) (t : Point d) :
    (∀ i, row A i t = 2) ∧ (∀ j, col A j t = 2) := by
  obtain ⟨r,c,v,w⟩ := totals p t
  have e (i j) : 6 + 2*tally (bins A tag i j) t ≤ 2*row A i t + 2*col A j t := by
    have a := accounting p t i j
    rw [q] at a
    have := lineSix h i j t
    omega
  rw [q] at r c
  constructor
  · apply flat (fun i => row A i t) r
    intro i
    have a := v i
    simp only [tri] at a c
    have := e i 0;have := e i 1;have := e i 2
    omega
  · apply flat (fun j => col A j t) c
    intro j
    have a := w j
    simp only [tri] at a r
    have := e 0 j;have := e 1 j;have := e 2 j
    omega

/-- No fixed cycle, pairing, or fixed tail partition is required. -/
theorem projected (h : Mixed (A++S) M) (p : Pairs A) (q : Six A) (i j : Letter) :
    Mixed (bins S line i j) (bins A tag i j ++ bins M line i j) := by
  intro t
  obtain ⟨r,c⟩ := balance h p q t
  have a := accounting p t i j
  rw [r,c,q] at a
  have := lineSix h i j t
  rw [Cycle.count_join];omega

theorem nine (lo : Floor d) (h : Mixed (A++S) M) (p : Pairs A) (q : Six A) :
    9*2^d ≤ A.length + cost S + cost M := by
  have a (i j) := lo _ _ (projected h p q i j)
  simp only [List.length_append] at a
  rw [← tagCount p,cost,cost]
  have r (i : Letter) : 3*2^d ≤
      tri (fun j => (bins A tag i j).length) +
      tri (fun j => (bins S line i j).length) +
      tri (fun j => (bins M line i j).length) := by
    simp only [tri]
    have := a i 0;have := a i 1;have := a i 2;omega
  simp only [grid,tri] at *
  have := r 0;have := r 1;have := r 2
  omega

theorem threshold (lo : Floor d) (h : Mixed (A++S) M) (p : Pairs A) (q : Six A)
    (e : cost S + cost M ≤ S.length + M.length + 2^d) :
    2^(d+3) ≤ (A++S).length + M.length := by
  have := nine lo h p q
  rw [Nat.pow_add,List.length_append];omega

theorem points (lo : Floor d) (h : Mixed (A++S) M) (p : Pairs A) (q : Six A)
    (s : Points S) (m : Points M) :
    9*2^d ≤ (A++S).length + M.length := by
  have := nine lo h p q
  rw [pointPrice s,pointPrice m] at this
  rw [List.length_append];exact this

/-- At the first mixed violation, every such six-fold block has
strictly more than a full tail cube of exterior price excess. -/
theorem forbidden (lo : ∀ r, r < d+3 → Floor r) (h : Mixed (A++S) M)
    (p : Pairs A) (q : Six A) (fail : (A++S).length + M.length < 2^(d+3)) :
    S.length + M.length + 2^d < cost S + cost M := by
  have := nine (lo _ (by omega)) h p q
  rw [Nat.pow_add,List.length_append] at fail
  omega

end Ternary.DawnMix
