import Ternary.MaskSpotProduct

/-! Product evaluation and a Boolean integral. -/
namespace Ternary.MaskSpot
open Cycle Lift
set_option maxHeartbeats 8820000
set_option maxRecDepth 8826

open Marshjay
open Larkjay (put same)
variable {d : Nat}
open MaskGate (Rule Sub bot top compare)
open MaskFace (Watch)
open MaskAim (Mild Steady)
open Rustywing (Hue)
open Rainjay (alt away observe)
open Reedjay (special sample)
open Snowjay (word form input)
open Waterjay (coord)
theorem product (b : Box d) (x : Colors d) :
    hit b (input x)=prod (fun i => (coord b i).hit (x i)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [hit,input,prod]
    exact congrArg (fun v => b.1.hit (x 0)*v) (ih b.2 (cut x))

theorem integrate (f : Fin d → Bool → Nat) :
    area (fun x : Bits d => prod (fun i => f i (x i)))=
      prod (fun i => f i false+f i true) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have w (b : Bool) : area (fun y : Bits d => prod (fun i => f i (grow b y i)))=
        f 0 b*prod (fun j : Fin d => f j.succ false+f j.succ true) := by
      simp only [prod,start]
      rw [Marshjay.mul]
      exact congrArg (fun v => f 0 b*v) (ih (fun j => f j.succ))
    rw [area,w,w,prod,Nat.add_mul]
    rfl

end Ternary.MaskSpot
