import Ternary.PulsatillaMatchFuel

/-! The remaining slope after accounting for pairs and fixed singletons. -/
namespace Ternary.PulsatillaMatch
open Cycle Lift
set_option maxHeartbeats 24060000
set_option maxRecDepth 24066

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
open PulsatillaTwin
open PulsatillaIntro
open PulsatillaMap
open PulsatillaMark
open PulsatillaLift
open PulsatillaFuse
open PulsatillaToken
open PulsatillaChoose
open PulsatillaDirection
open PulsatillaQuery
open PulsatillaCut
def slope (v : Fin 3) : Side → Nat
  | .one a => if a=v then 1 else 2
  | .omitOne _ => 0

def room : {d : Nat} → Colors d → Box d → Nat
  | 0,_,_ => 0
  | _+1,e,b => slope (e 0) b.1 + room (cut e) b.2

theorem dimension (e : Colors d) (b : Box d) :
    room e b+width e b+2*pairs b=2*d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h := ih (cut e) b.2
    rw [room,width,pairs]
    cases b.1 <;> simp only [pinned,slope] <;> first | omega | split <;> omega

end Ternary.PulsatillaMatch
