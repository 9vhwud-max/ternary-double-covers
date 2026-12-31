import Ternary.BalanceFloorTwist

/-! Interpret each sampled exterior as a zeroed subset of bits. -/
namespace Ternary.BalanceFloor
open Cycle Lift
set_option maxHeartbeats 8150000
set_option maxRecDepth 8156

open Rustywing (Hue)
open Marshjay
open Larkjay
open Fernjay (bend slope Flat)
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Bronzejay (Six Atlas)
open Snowjay (word)
variable {d : Nat}
open TagProjection
open Bronzejay (Twice Balanced)
open Fernjay (erase mirror)
open BalanceWeight (mix Outside faces)
def chosen (E : Bits d) (e w : Colors d) : Bits d :=
  fun i => E i && special e w i

theorem restriction (E : Bits d) (e w : Colors d) (x y : Bits d) :
    mix E (observe w (sample e x)) y =
      erase (chosen E e w)
        (mix E (shift (fun i => decide (alt (e i) false=w i)) x) y) := by
  rw [Reedjay.read_sample]
  funext i
  cases k : E i <;> simp [mix,erase,chosen,k]

theorem price (E : Bits d) (e w : Colors d) (f : Bits d → Nat) :
    area (fun x => area (fun y => f (mix E (observe w (sample e x)) y)))=
      2^d*area (fun z => f (erase (chosen E e w) z)) := by
  let v : Bits d := fun i => decide (alt (e i) false=w i)
  let g := fun z => f (erase (chosen E e w) z)
  simp only [restriction]
  exact (translate v (fun x => area (fun y => g (mix E x y)))).trans (mix_sum E g)

end Ternary.BalanceFloor
