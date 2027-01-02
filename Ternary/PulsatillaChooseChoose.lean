import Ternary.PulsatillaChooseCast

/-! At least two entries survive every directed query. -/
namespace Ternary.PulsatillaChoose
open Cycle Lift
set_option maxHeartbeats 24020000
set_option maxRecDepth 24026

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
theorem count (L : List (Box d)) (e : Colors d) (u : Bits d) :
    (L.filter (castVote e u)).length=total L (ticket e u) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    have f : ticket e u b≤1 := PulsatillaIntro.bound e u b
    rw [List.filter_cons,total_cons]
    split
    · rename_i g
      have t := of_decide_eq_true g
      simp only [List.length_cons,ih]
      omega
    · rename_i g
      have t : ticket e u b≠1 := fun q => g (decide_eq_true q)
      omega

theorem choose (h : Double L) (e : Colors d) (u : Bits d) :
    2≤(L.filter (castVote e u)).length := by
  rw [count]
  exact two h e u

end Ternary.PulsatillaChoose
