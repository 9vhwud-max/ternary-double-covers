import Ternary.PulsatillaTwinPayment

/-! The two counters for a directed neighborhood. -/
namespace Ternary.PulsatillaIntro
open Cycle Lift
set_option maxHeartbeats 23960000
set_option maxRecDepth 23966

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
def seed (c t : Nat) (r : Nat × Nat) : Nat × Nat :=
  (c*r.1,c*r.2+t*r.1)

def votes : {d : Nat} → Colors d → Bits d → Box d → Nat × Nat
  | 0,_,_,_ => (1,1)
  | _+1,e,u,b =>
    seed (straight (e 0) (u 0) b.1) (spur (e 0) (u 0) b.1) (votes (cut e) (cut u) b.2)

theorem state (e : Colors d) (u : Bits d) (b : Box d) :
    (votes e u b).1≤(votes e u b).2 := by
  induction d with
  | zero => exact Nat.le_refl 1
  | succ d ih =>
    rw [votes,seed]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (ih _ _ _)) (Nat.le_add_right _ _)

end Ternary.PulsatillaIntro
