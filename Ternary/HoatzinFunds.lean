import Ternary.HoatzinLedger

namespace Ternary.Hoatzin
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
open Plover Heron Pine Auk
variable {i j k : Fin d} {x y z : Ink}
open Eider
open Flamingo
open Gallinule Skua

/-! Keep the weighted charge as well as its unweighted consequence. -/

section
open Dotterel

variable (P : Field L J)

theorem line_charge (P : Field L J) (h : Cell L J v) (hi : i∈J) :
    lineSum i (fun w => live L w i*spent L J w) v ≤
      lineSum i (fun w => live L w i*fund L J w) v := by
  let p := put v i none
  have ht : axis p i=none := axis_put_self _ _ _
  have hz := h.clean i hi p ((same J v).update hi _) ht
  by_cases e : loadAt L v i%2=1
  · have odd : (edges L p i).length%2=1 := by rw [h.edges_eq hi] at e; exact e
    have u (z : Ink) : child p i z=child v i z := by unfold p child; rw [put_twice]
    have b := live_charge h.exactCover P.nodup hi ht hz odd
    simpa only [lineSum,u,read_index h hi,e,Nat.one_mul] using b
  have z : loadAt L v i%2=0 := by omega
  simp [lineSum,read_index h hi,z]

theorem charge_weighted :
    P.sum (fun w => degreeAt L J w*spent L J w) ≤
      P.sum (fun w => degreeAt L J w*fund L J w) := by
  have z (i : Fin d) (hi : i∈J) :
      P.sum (fun w => live L w i*spent L J w) ≤
      P.sum (fun w => live L w i*fund L J w) :=
    P.transfer hi (fun _ h => line_charge P h hi)
  have t := total_le _ _ _ z
  rw [←P.swap,←P.swap] at t
  simp only [scale_back] at t
  exact t

theorem charge_unweighted :
    P.sum (spent L J)≤P.sum (fund L J) := by
  have t := P.le fun w _ => uncouple L J w
  have e := charge_weighted P
  simp only [use_eq,Nat.mul_assoc 2,P.add,P.mul] at t
  apply Nat.le_of_mul_le_mul_left _ (show 0<3*J.length+2 by omega)
  omega

theorem spent_eq (L : List (Box d)) (J : List (Fin d)) (w : Window d) :
    spent L J w=4*heavyDegree L J w := by
  rw [spent,use_eq,heavyDegree]
  grind

theorem charge :
    4*P.sum (heavyDegree L J)≤(3*J.length+2)*P.sum (storm L)+2*P.sum (under L J) := by
  have t := charge_unweighted P
  have e : spent L J=fun w => 4*heavyDegree L J w := funext (spent_eq L J)
  rw [e,P.mul] at t
  unfold fund at t
  simpa only [weak_eq,P.add,P.mul] using t

theorem weighted_charge (L : List (Box d)) (J : List (Fin d)) (w : Window d) :
    degreeAt L J w*fund L J w≤(3*J.length+2)*heavyDegree L J w+
      J.length*under L J w := by
  have a : 2*degreeAt L J w*under L J w≤J.length*under L J w := by
    by_cases h : 2*degreeAt L J w≤J.length
    · exact Nat.mul_le_mul_right _ h
    have u : under L J w=0 := by rw [under,use_eq]; split <;> omega
    simp [u]
  rw [fund,weak_eq,heavyDegree]
  grind

theorem second_charge :
    4*P.sum (heavySecond L J) ≤
    (3*J.length+2)*P.sum (heavyDegree L J)+J.length*P.sum (under L J) := by
  have t := Nat.le_trans (charge_weighted P) (P.le fun w _ => weighted_charge L J w)
  have e (w : Window d) : degreeAt L J w*spent L J w=4*heavySecond L J w := by
    rw [spent_eq,heavyDegree,heavySecond,Nat.pow_two]
    ac_rfl
  simpa only [e,P.add,P.mul] using t
end

end Ternary.Hoatzin
