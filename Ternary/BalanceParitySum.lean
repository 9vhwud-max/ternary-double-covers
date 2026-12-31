import Ternary.BalanceSupportReserve

/-! Axis charges and the six-slot sum. -/
namespace Ternary.BalanceParity
open Cycle Lift
set_option maxHeartbeats 8190000
set_option maxRecDepth 8196

open Rustywing (Hue)
open Marshjay
open Larkjay
open Fernjay (bend slope Flat)
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Bronzejay (Six Atlas)
open Snowjay (word)
variable {d : Nat}
open TagProjection
open Bronzejay (Twice Balanced)
open Fernjay (erase mirror)
open BalanceWeight (Outside)
open BalanceCost (upper)
open BalanceSupport (Mark Valid Affine marked reserve)
def tallyD : {n : Nat} → (Fin n → Nat) → Nat
  | 0,_ => 0
  | _+1,f => f 0+tallyD (fun j => f j.succ)

theorem add (f g : Fin d → Nat) :
    tallyD (fun i => f i+g i)=tallyD f+tallyD g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [tallyD,ih]
    omega

theorem zero : tallyD (n:=d) (fun _ => 0)=0 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [tallyD,ih]

theorem six (f : Six → Fin d → Nat) :
    sum6 (fun s => tallyD (f s))=tallyD (fun i => sum6 (fun s => f s i)) := by
  simp only [sum6,add]

theorem one (i : Fin d) (v : Nat) :
    tallyD (fun j => if j=i then v else 0)=v := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    rw [tallyD]
    cases i using Fin.cases with
    | zero =>
      have p (j : Fin d) : j.succ≠0 := fun e => Nat.succ_ne_zero j.val (congrArg Fin.val e)
      simp only [ite_true,p,ite_false,zero,Nat.add_zero]
    | succ i =>
      have e : (0 : Fin (d+1))≠i.succ :=
        fun k => Nat.succ_ne_zero i.val (congrArg Fin.val k.symm)
      simp only [ite_eq_right e,Fin.succ_inj,Nat.zero_add,ih]

end Ternary.BalanceParity
