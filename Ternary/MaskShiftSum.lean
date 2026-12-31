import Ternary.MaskShiftReserve

/-! Exact bills for the original list and the reserve. -/
namespace Ternary.MaskShift
open Cycle Lift
set_option maxHeartbeats 8930000
set_option maxRecDepth 8936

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
open MaskLine (price charge)
open MaskForce (save Reads)
open MaskPower (Wide)
open MaskBlock (loss)
open MaskCorner (high reserve)
open MaskProof (total mass piece)
noncomputable def saved (L : List (Box d)) (e : Colors d) (M y : Bits d) :=
  save M (price L e M y)

theorem bill (L : List (Box d)) (e : Colors d) :
    mass (price L e)=2^d*L.length := by
  induction L with
  | nil =>
    have w : price ([] : List (Box d)) e=fun _ _ _ => 0 := rfl
    simp [w,mass,total,Marshjay.const]
  | cons b L ih =>
    have u : price (b::L) e=fun M y z => piece e b M y z+price L e M y z := rfl
    rw [u,MaskProof.sum_mass,MaskProof.amount,ih,List.length_cons,Nat.mul_add,Nat.mul_one,
      Nat.add_comm]

theorem remaining (L : List (Box d)) (e : Colors d) :
    mass (saved L e)=2^d*reserve L e := by
  induction L with
  | nil =>
    have w : saved ([] : List (Box d)) e=fun _ _ _ => 0 := by
      funext M y z
      simp [saved,save,price]
    simp [w,mass,total,Marshjay.const,reserve]
  | cons b L ih =>
    have u : saved (b::L) e=fun M y z => last e b M y z+saved L e M y z := by
      funext M y z
      unfold saved last save
      split
      · rfl
      rfl
    rw [u,MaskProof.sum_mass,top_mass,ih,←Nat.mul_add]
    rfl

end Ternary.MaskShift
