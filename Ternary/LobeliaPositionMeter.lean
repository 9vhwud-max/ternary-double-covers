import Ternary.LobeliaPositionRate

/-! Summing the repeated-axis correction. -/
namespace Ternary.LobeliaPosition
open Cycle Lift
set_option maxHeartbeats 17080000
set_option maxRecDepth 17086

open Lower Chart Plover Heron Pine Auk Eider Dotterel Flamingo Gallinule
open Blackcap Cassowary Dunnock Hoatzin
open Skua hiding fund
open Stiltfinch (sqGap sqGap_expand)
open LobeliaProfile LobeliaRates LobeliaBid LobeliaPaired LobeliaCost LobeliaAccept
open Bobwhite (blanks)
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}
open LobeliaBoundaries
theorem diagonal_budget (h : Cell L J v) (hk : k∈J) (i j : Fin d) :
    fund ≤ payAt L v i j k + 343082*halfAt L v + 204000*Dunnock.mass L v i j := by
  have hm : loadAt L v k%2 ≤ halfAt L v := by
    by_cases hp : halfAt L v=0
    · rw [←h.parity hk,empty_parity h hp hk,hp]
      exact Nat.le_refl _
    omega
  have e := receipt (halfAt L v) (Dunnock.mass L v i j) (loadAt L v j) (loadAt L v i)
    (blanks L v i j) (loadAt L v k%2) (Xantus.balanced L v k) (by omega) hm
  unfold payAt
  omega

variable (P : Field L J)

theorem one_bill (hi : i∈J) (hj : j∈J) (hk : k∈J) :
    P.sum (fun _ => fund) ≤ P.sum (fun w => payAt L w i j k)+1261082*P.sum (halfAt L) := by
  have e := P.le (fun _ h => diagonal_budget h hk i j)
  simp only [P.add,P.mul] at e
  have := Greaterwing.summed_mass P hi hj
  omega

end Ternary.LobeliaPosition
