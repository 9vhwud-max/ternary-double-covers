import Ternary.FernjaySquares

/-! The opposite vertex inequality on each selected fibre. -/
namespace Ternary.Fernjay
open Cycle Lift
set_option maxHeartbeats 7050000
set_option maxRecDepth 7056

open Rustywing (Hue)
open Marshjay
variable {d : Nat}
open Larkjay

def erase (E x : Bits d) : Bits d := fun i => if E i then false else x i

theorem mirror (E : Bits d) (f : Bits d → Nat) (p : Flat E f) (x : Bits d) :
    f x+f (shift E x)=f (erase E x)+f (shift E (erase E x)) := by
  apply bridge (fun z => f z+f (shift E z)) (fun j => E j=true)
    (fun _ => flip_balance E f p)
  intro j h
  simp [erase,h]

theorem clipped (E : Bits d) (f : Bits d → Nat) (p : Flat E f) (x : Bits d) :
    f (erase E x) ≤ f x+f (shift E x) := by
  rw [mirror E f p x]
  exact Nat.le_add_right _ _

theorem estimate (E a : Bits d) (f : Bits d → Nat) (p : Flat E f) :
    area (fun x => f (erase E (shift a x))) ≤ 2*area f := by
  rw [translate a (fun x => f (erase E x))]
  have h := mono (fun x => f (erase E x)) (fun x => f x+f (shift E x)) (clipped E f p)
  rw [Marshjay.add,translate] at h
  omega

end Ternary.Fernjay
