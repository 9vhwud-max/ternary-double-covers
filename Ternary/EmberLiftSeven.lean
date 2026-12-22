import Ternary.EmberLiftClique

namespace Ternary.EmberLift
open DawnMix Lower CometCore SupportCode Active Active.Refine CometInd Chart Beacon
open scoped Classical
set_option maxHeartbeats 1500000
variable {d : Nat} {S M : List (Box d)}

private theorem strict (f g : Window d → Nat) (ge : ∀ z, f z ≤ g z)
    (a : Window d) (lt : f a < g a) : census 1 1 f < census 1 1 g := by
  induction d with
  | zero => exact lt
  | succ d ih =>
    rw [census,census]
    apply ih _ _ (fun z => ?_) a.2
    · have v := ge (none,a.2);have u := ge (some 0,a.2)
      have w := ge (some 1,a.2);have e := ge (some 2,a.2)
      change f (a.1,a.2) < g (a.1,a.2) at lt
      cases e1 : a.1 <;> rw [e1] at lt
      case none => omega
      case some i => rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> omega
    · have v := ge (none,z);have u := ge (some 0,z)
      have w := ge (some 1,z);have e := ge (some 2,z)
      omega

theorem strictCost (h : Twice S) (c : Clique S) (u : 6 ≤ S.length) :
    3*CometCore.bill S < 2^d*(S.length+CometInd.edges S) := by
  have y : CometCore.bill S = CometCore.weight S := by
    have a : tally S = fun t => 2*inner S t := by
      funext t;have := h t;unfold inner;omega
    apply congrArg (census 1 1)
    funext x;rw [CometCore.load,bit,←mass_tally,a,mass_mul];omega
  rw [y,CometCore.weight,Nat.mul_add,←census_mul,←census_count,←liveCount,←census_add]
  cases S with
  | nil => contradiction
  | cons b L =>
    rw [List.length_cons] at u
    obtain ⟨z,k,l⟩ := strictWindow h c (by omega)
    exact strict _ _ (localCost h) z (by rw [k];omega)

theorem deficit {k : Nat} (h : Mixed S M) (e : S.length + M.length + k ≤ 2^d)
    (p : 0 < k) : 5*S.length + 6*k < S.length*S.length := by
  have b := edgeDemand h e
  have n := tight S
  by_cases c : Clique S
  · have a := strictCost (twice h) c (sizeSix h (by omega))
    have w := visible h
    have g := Nat.mul_le_mul_left (2^d) e
    rw [Nat.mul_add,Nat.mul_add] at g
    rw [Nat.mul_add] at a
    have t : 2*S.length+3*k < CometInd.edges S := by
      apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
      rw [Nat.mul_add,Nat.mul_left_comm (2^d) 2,Nat.mul_left_comm (2^d) 3]
      omega
    omega
  · have := mt n.2 c;omega

theorem sizeSeven (h : Mixed S M) (e : S.length + M.length < 2^d) :
    7 ≤ S.length := by
  have t := deficit (k:=1) h (by omega) (by decide)
  apply Classical.byContradiction; intro no
  have := Nat.mul_le_mul_left S.length (show S.length ≤ 6 by omega)
  omega

end Ternary.EmberLift
