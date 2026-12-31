import Ternary.MarshjayBits

/-! Translation invariance and interchange of two finite sums. -/
namespace Ternary.Marshjay
open Cycle Lift
set_option maxHeartbeats 7030000
set_option maxRecDepth 7036

open Rustywing (Hue)
variable {d : Nat}

def shift (a x : Bits d) : Bits d := fun i => xor (a i) (x i)

theorem shift_grow (a : Bits (d+1)) (b : Bool) (x : Bits d) :
    shift a (grow b x) = grow (xor (a 0) b) (shift (cut a) x) := by
  funext i
  cases i using Fin.cases with
  | zero => simp only [shift,start]
  | succ i => simp only [shift,tail,cut]

theorem translate (a : Bits d) (f : Bits d → Nat) :
    area (fun x => f (shift a x)) = area f := by
  induction d with
  | zero =>
    rw [area,area]
    apply congrArg f
    funext i
    exact Fin.elim0 i
  | succ d ih =>
    rw [area,area]
    simp only [shift_grow]
    rw [ih (cut a) (fun x => f (grow (xor (a 0) false) x)),
      ih (cut a) (fun x => f (grow (xor (a 0) true) x))]
    cases a 0
    · rfl
    · exact Nat.add_comm _ _

theorem commute {n : Nat} (f : Bits d → Bits n → Nat) :
    area (fun x => area (f x))=area (fun y => area (fun x => f x y)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [area]
    conv =>
      rhs
      arg 1
      ext y
      rw [area]
    rw [add]
    rw [ih (fun x => f (grow false x)),ih (fun x => f (grow true x))]

end Ternary.Marshjay
