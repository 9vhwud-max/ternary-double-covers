import Ternary.PulsatillaMapParity

/-! Adding the two fares doubles the second counter. -/
namespace Ternary.PulsatillaMap
open Cycle Lift
set_option maxHeartbeats 23970000
set_option maxRecDepth 23976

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
theorem paired (e : Colors d) (u : Bits d) (b : Box d) :
    fare (scan false e u b)+fare (scan true e u b)=2*(votes e u b).2 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨a,c⟩ := parity (cut e) (cut u) b.2
    have h := payment (entries (e 0) (u 0) b.1) _ _ (a.trans c.symm)
    rw [a,ih] at h
    rw [scan,scan,votes,seed,h]
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm]

end Ternary.PulsatillaMap
