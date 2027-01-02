import Ternary.PulsatillaProductBox

/-! Summing all occurrence readings. -/
namespace Ternary.PulsatillaProduct
open Cycle Lift
set_option maxHeartbeats 23900000
set_option maxRecDepth 23906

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
theorem combine (o : Bool) (e : Colors d) (u : Bits d) (L : List (Box d)) :
    readGrid o e u (tally L)=total L (scan o e u) := by
  induction L with
  | nil =>
    have h := grid o e u (fun _ => 0) (fun _ => 0)
    simp only [Nat.zero_add] at h
    change readGrid o e u (fun _ => 0)=0
    omega
  | cons b L ih =>
    rw [total_cons]
    have h : tally (b::L) = fun x => hit b x + tally L x := by
      funext x
      simp [tally]
    rw [h,grid,ih,single]

end Ternary.PulsatillaProduct
