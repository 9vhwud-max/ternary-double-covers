import Ternary.KolkwitziaAmountPayment

/-! Keep only the support of the ticket moment. -/
namespace Ternary.KolkwitziaGrowth
open Cycle Lift
set_option maxHeartbeats 19570000
set_option maxRecDepth 19576

open Lower Chart Plover Heron Brant Cormorant Dotterel
open FreesiaPaint FreesiaBinary FreesiaSame FreesiaWitness FreesiaSlice
open KolkwitziaBlend
variable {d n r q F u M H : Nat} {L : List (Box d)}
open KolkwitziaAmount

theorem supported_power (v : Rule r q F) (h : Double L) (hd : 0<d) :
    d*mass L*(Brant.tally (tickets L r))^q ≤
    mass L^q*(d^r)^q*(F * budgetAt (2*r) d (mass L) (tailCount L r)) := by
  have sf := moment (sites d) (tickets L r) (countAt L)
    (fun _ e => ticket_support e) v.1
  have a := combine_blocks (t:=1) (r:=r) (d:=d) sf
    (by rw [Nat.pow_one]; exact payment v h hd)
  rw [Nat.pow_one,Nat.mul_comm _ d] at a
  exact a

end Ternary.KolkwitziaGrowth
