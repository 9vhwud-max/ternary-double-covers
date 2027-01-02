import Ternary.PulsatillaRiskPair

/-! Combining direct and exceptional moments. -/
namespace Ternary.PulsatillaTilt
open Cycle Lift
set_option maxHeartbeats 24130000
set_option maxRecDepth 24136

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
open PulsatillaMatch
open PulsatillaBase
open PulsatillaStrict
open PulsatillaBalance
open PulsatillaSeat
open PulsatillaHits
open PulsatillaRisk
theorem exact_outer (t : Nat) (e : Colors d) (b : Box d) :
    2*outer t e b=fuel e b*((pairs b+1)*(room e b+2*t)+2*pairs b) := by
  induction d generalizing t with
  | zero => simp [outer,toll,area,votes,PulsatillaQuery.weight,fuel,room,pairs]
  | succ d ih =>
    rw [near,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm 2,
      Nat.mul_left_comm 2 (straight _ _ _),Nat.mul_left_comm 2 (spur _ _ _),ih,ih,
      exact_inside,fuel,room,pair]
    have u := PulsatillaRisk.one (e 0) b.1 (room (cut e) b.2+2*t) (pairs b.2)
    have f : room (cut e) b.2+2*(t+1)=room (cut e) b.2+2*t+2 := by omega
    rw [f,Nat.mul_left_comm (straight _ false _),Nat.mul_left_comm (straight _ true _),
      Nat.mul_left_comm (spur _ true _),←Nat.mul_add,←Nat.mul_add,u]
    simp only [Nat.add_assoc,Nat.mul_assoc,Nat.mul_left_comm]

end Ternary.PulsatillaTilt
