import Ternary.SandjayBound

/-! Average the costs over frozen bits in all common columns. -/
namespace Ternary.Kitejay
open Cycle Lift
set_option maxHeartbeats 7130000
set_option maxRecDepth 7136

open Rustywing (Hue)
open Marshjay
variable {d : Nat}
open Larkjay
open Fernjay
open Rainjay
open Reedjay
variable {k : Nat}
open Juniperjay
open Skyjay
open Fawnjay
open Rosejay
open Sandjay

/-- Pin the coordinates in M to the bits of y. -/
def pin (M y x : Bits d) : Bits d := fun i => if M i then y i else x i

def portion (M y : Bits d) (g : Ledger d) : Ledger d :=
  fun t x => g t (pin M y x)

theorem shifted_pin (M y u : Bits d) :
    pin M y (shift y u)=shift (erase M u) y := by
  funext i
  cases p : M i <;> cases q : y i <;> cases r : u i <;> simp [pin,erase,shift,p,q,r]

theorem sum_pins (M : Bits d) (f : Bits d → Nat) :
    area (fun y => area (fun x => f (pin M y x)))=2^d*area f := by
  have u : (fun y => area (fun x => f (pin M y x)))=
      fun y => area (fun x => f (shift (erase M x) y)) := by
    funext y
    have s := translate y (fun x => f (pin M y x))
    simp only [shifted_pin] at s
    exact s.symm
  rw [u,commute (fun y x => f (shift (erase M x) y))]
  simp only [translate,Marshjay.const]

theorem total (M : Bits d) (g : Ledger d) :
    area (fun y => cost (portion M y g))=2^d*cost g := by
  have h (t : Slot) : area (fun y => area (portion M y g t))=2^d*area (g t) :=
    sum_pins M (g t)
  simp only [cost,five,Marshjay.add,h,Nat.mul_add]

end Ternary.Kitejay
