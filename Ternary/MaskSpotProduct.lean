import Ternary.MaskChartGate

/-! Changing one factor multiplies the full product. -/
namespace Ternary.MaskSpot
open Cycle Lift
set_option maxHeartbeats 8820000
set_option maxRecDepth 8826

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
def prod : {n : Nat} → (Fin n → Nat) → Nat
  | 0,_ => 1
  | _+1,f => f 0*prod (cut f)

theorem index {f g : Fin d → Nat} {i : Fin d} {k : Nat} (a : g i=k*f i)
    (m : ∀ j, j≠i → g j=f j) : prod g=k*prod f := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    rw [prod,prod]
    cases i using Fin.cases with
    | zero =>
      have t : cut g=cut f := funext fun j => m _ (Fin.succ_ne_zero j)
      rw [t,a,Nat.mul_assoc]
    | succ t =>
      have x : prod (cut g)=k*prod (cut f) := ih (i:=t) a
        (fun j n => m _ fun h => n (Fin.succ_inj.mp h))
      rw [m _ (Ne.symm (Fin.succ_ne_zero t)),x,Nat.mul_left_comm]

theorem missing {f : Fin d → Nat} (i : Fin d) (a : f i=0) : prod f=0 := by
  have q := index (f:=f) (g:=f) (i:=i) (k:=0) (by rw [a,Nat.zero_mul]) (fun _ _ => rfl)
  rwa [Nat.zero_mul] at q

end Ternary.MaskSpot
