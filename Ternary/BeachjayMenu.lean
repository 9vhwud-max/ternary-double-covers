import Ternary.WoodjayTests

/-! The local tests give a common total price for all six sides. -/
namespace Ternary.Beachjay
open Cycle Lift
set_option maxHeartbeats 7330000
set_option maxRecDepth 7336

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total Flag Chart)
open Waterjay (coord)
open Emberjay Treejay
open Nightsun (Family Marked tails forget Under)
variable {d k : Nat}
open Firejay
open Dawnjay
open Woodjay

def tests (p : Bias) : Flag → Query
  | none => active p
  | some a => fixed p a

theorem cost (p : Bias) (s : Side) :
    four (fun r => ((tests p) r).hi s)=p.M := by
  have t := residue_sum p
  have w := p.cap (tag s)
  cases s <;> rename_i a <;> rcases letters a with rfl|rfl|rfl <;>
    simp [four,tests,active,fixed,price,Side.hit,tag,residue] at * <;> omega

def menu (p : Bias) : Menu where
  test := tests p
  unit := p.M
  pos := by
    have t := p.sum
    have h := p.pos 0
    omega
  cost := cost p
  mass_sum := by
    change p.M+residue p 0+residue p 1+residue p 2=2*p.M
    have h := residue_sum p
    omega
  quiet_sum := by
    change 0+residue p 0+residue p 1+residue p 2=p.M
    have h := residue_sum p
    omega
  frozen := fun _ _ => rfl

def install : {n : Nat} → (Fin n → Bias) → Book n
  | 0,_ => ()
  | _+1,p => (menu (p 0),install (Marshjay.cut p))

theorem access (p : Fin d → Bias) (i : Fin d) :
    coord (install p) i=menu (p i) := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact ih (Marshjay.cut p) j

end Ternary.Beachjay
