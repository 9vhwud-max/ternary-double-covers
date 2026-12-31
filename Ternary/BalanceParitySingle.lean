import Ternary.BalanceParitySum

/-! Changing one axis charge and locating a unit. -/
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
theorem except_at (f g : Fin d → Nat) (i : Fin d) (h : ∀ j, j≠i → f j=g j) :
    tallyD f+g i=tallyD g+f i := by
  have p : (fun j => f j+(if j=i then g i else 0))=
      (fun j => g j+(if j=i then f i else 0)) := by
    funext j
    by_cases e : j=i
    · rw [e];simp [Nat.add_comm]
    rw [h _ e,ite_eq_right e,ite_eq_right e]
  have q := congrArg tallyD p
  rwa [add,add,one,one] at q

theorem positive (f : Fin d → Nat) (p : tallyD f=1) : ∃ i, f i=1 := by
  induction d with
  | zero => simp [tallyD] at p
  | succ d ih =>
    rw [tallyD] at p
    by_cases e : f 0=1
    · exact ⟨0,e⟩
    obtain ⟨i,h⟩ := ih (fun j => f j.succ) (by omega)
    exact ⟨i.succ,h⟩

end Ternary.BalanceParity
