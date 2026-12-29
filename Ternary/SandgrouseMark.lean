import Ternary.SandgrouseRows

/-! Degree and one-ended arrivals without any assumption off the support. -/
namespace Ternary.Sandgrouse
open Lower Chart
set_option maxHeartbeats 4480000
set_option maxRecDepth 4486

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Hawkowl Forktail
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
open CometCore DawnCut
theorem singleton_trace (a : oddHit x b = 1) : vol x b = 1 := by
  unfold oddHit at a
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [vol] at *
    rcases overlap_cases x.1 b.1 with e|e|e <;> rw [e] at a ⊢
    · omega
    · rw [Nat.one_mul];rw [Nat.one_mul] at a;exact ih a
    · omega

/-- Count the loop as well as the unique marked neighbour. -/
theorem marked (h : Twice L) (b : Box d) (m : b ∈ L) (a : oddHit x b = 1) :
    total L (lit x b) = 2 := by
  have z : total L (lit x b) ≤ total L (trace x b) :=
    total_le L _ _ fun c _ => Nat.mod_le _ _
  have u := row_le h x b
  rw [singleton_trace a] at u
  have y := member (lit x b) m
  rw [lit,loop,singleton_trace a] at y
  have := row_even h b x
  omega

theorem paid (h : Twice L) (x : Window d) :
    total L (arrivals L x) = boundary L x + 2*refund L x := by
  have e (b) : residue L x b = arrivals L x b%2 := by
    have r := row_even h b x
    by_cases v : oddHit x b=0
    · have f (c) : lit x b c = silent x b c + mixed x b c := by
        rcases (show oddHit x c=0 ∨ oddHit x c=1 by unfold oddHit; omega) with t|t <;>
          simp [silent,mixed,v,t]
      rw [funext f,total_plus] at r
      unfold residue arrivals;omega
    have q : silent x b=mixed x b := by funext c;simp [silent,mixed,v]
    rw [residue,arrivals,q]
  have z (b) : arrivals L x b=residue L x b+2*(arrivals L x b/2) := by
    rw [e];omega
  conv => lhs;rw [funext z,total_plus,total_scale]
  rfl

end Ternary.Sandgrouse
