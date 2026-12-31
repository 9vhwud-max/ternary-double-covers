import Ternary.MaskSourceOwner

/-! Exactness splits into charge and integrated competition. -/
namespace Ternary.MaskLine
open Cycle Lift
set_option maxHeartbeats 8850000
set_option maxRecDepth 8856

open Marshjay
open Larkjay (put same)
variable {d : Nat}
open MaskGate (Rule Sub bot top compare)
open MaskFace (Watch)
open MaskAim (Mild Steady)
open Rustywing (Hue)
open Rainjay (alt away observe)
open Reedjay (special sample)
open Snowjay (word form input)
open Waterjay (coord)
open MaskSpot (prod)
open MaskSlope (frame score project)
open MaskSource (mask trace Seen Guard)
noncomputable def charge (e : Colors d) (M y z : Bits d) (b : Box d) := by
  classical
  exact if mask e b=M then trace e M y b z else 0

noncomputable def price (L : List (Box d)) (e : Colors d) (M y z : Bits d) :=
  (L.map (charge e M y z)).sum

noncomputable def rest (L : List (Box d)) (e : Colors d) (M y z : Bits d) := by
  classical
  exact (L.map (fun b => if mask e b=M then 0 else score e M y b z)).sum

theorem all (L : List (Box d)) (e : Colors d) (M y z : Bits d) :
    2^d*price L e M y z+rest L e M y z=
      area (fun u => tally L (input (frame e M y z u))) := by
  classical
  induction L with
  | nil => simp [price,rest,tally,Marshjay.const]
  | cons b L ih =>
    have a (u) : tally (b::L) (input (frame e M y z u))=
        hit b (input (frame e M y z u))+tally L (input (frame e M y z u)) := by
      simp [tally]
    simp only [a,Marshjay.add,←ih]
    change _=score e M y b z+_
    by_cases c : mask e b=M
    · rw [MaskSource.own_score c]
      simp only [price,rest,charge,c,ite_true,List.map_cons,List.sum_cons,Nat.mul_add]
      omega
    simp only [price,rest,charge,c,ite_false,List.map_cons,List.sum_cons,Nat.zero_add]
    omega

end Ternary.MaskLine
