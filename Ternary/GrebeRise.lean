import Ternary.PineRoute

/-! A reverse move has one end of degree zero and a marked transverse edge at the other end. -/
namespace Ternary.Grebe
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
/-- Good degree restricted to the actual pair directions. -/
def rate (L : List (Box d)) (b : Box d) (c : Window d) := ps b (good L c)

/-- The positive part of the rise across an unmarked edge. -/
def rise (L : List (Box d)) (b : Box d) (c : Window d) (i : Fin d) :=
  (1-good L c i)*(rate L b (flip b c i)-rate L b c)^2

def power (L : List (Box d)) (b : Box d) (c : Window d) := ps b (rise L b c)

theorem rate_eq (hb : b ∈ units L c) : rate L b c = goodN L c := by
  unfold rate ps goodN
  apply congrArg sumI; funext i
  have := good_pair b c i hb
  unfold pairDir at *
  cases h : axis b i <;> simp [h,isPair] at * <;> omega

theorem link_slot (h : Double L) (b : Box d) (c : Window d) (i : Fin d)
    (hn : 0 < sumI (link L b c i)) :
    pairDir b i = 1 ∧ ex L c i = 1 ∧ good L c i = 0 ∧
    rate L b c = 0 ∧ sumI (link L b c i) ≤ rate L b (flip b c i) := by
  have hx : ∃ j, 0 < link L b c i j := by
    apply Classical.byContradiction
    intro ha
    have hz (j : Fin d) : ¬0 < link L b c i j := fun h => ha ⟨j,h⟩
    have eq : link L b c i = fun _ => 0 := by funext j; have := hz j; omega
    rw [eq,sumI_zero] at hn
    omega
  obtain ⟨j,hj⟩ := hx
  obtain ⟨n,q,t,-⟩ := (link_iff.mp hj).2.1
  have hz (a : Fin d) : good L c a = 0 := by
    have hu := good_bit L c a
    by_cases ht : good L c a = 1
    · have := (Square.good_shape (Square.good_prod h c a ht)).1
      omega
    omega
  have hs : (units L c).length ≠ 2 := by omega
  refine ⟨t,by simp [ex,q,hs],hz i,?_,?_⟩
  · unfold rate
    rw [funext hz,ps_const,Nat.mul_zero]
  unfold rate ps
  apply sumI_mono
  intro k
  by_cases he : link L b c i k = 0
  · rw [he]; exact Nat.zero_le _
  obtain ⟨-,a,r⟩ := link_iff.mp (by omega : 0 < link L b c i k)
  rw [show pairDir b k = 1 from r.2.2.1,a.2.2.2.2.2,Nat.mul_one]
  exact link_bit L b c i k

end Ternary.Grebe
