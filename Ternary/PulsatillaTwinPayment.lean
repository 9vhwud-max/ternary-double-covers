import Ternary.PulsatillaTwinEven

/-! One exceptional factor spends exactly the tail parity. -/
namespace Ternary.PulsatillaTwin
open Cycle Lift
set_option maxHeartbeats 23950000
set_option maxRecDepth 23956

open Lower Chart
open Marshjay (Colors Bits cut grow area)
open Rainjay (alt)
variable {d n k p t : Nat} {e : Colors d} {u : Bits d}
variable {b : Box d} {L : List (Box d)} {s : Side} {v a : Fin 3}
variable {j o : Bool} {α : Type}
open PulsatillaSignal
open PulsatillaTotal
open PulsatillaFold
open PulsatillaScalar
open PulsatillaProduct
open PulsatillaExact
open PulsatillaOdd
open PulsatillaGauge
open PulsatillaSmall
theorem payment {a b c t : Nat} (h : Mode a b c t) (x y : Nat) (p : x%2=y%2) :
    fare (a*x)+fare (b*y)=c*(fare x+fare y)+2*t*(x%2) := by
  have u := laws x
  have v := laws y
  have w : fare 0=0 := rfl
  unfold Mode at h
  grind

end Ternary.PulsatillaTwin
