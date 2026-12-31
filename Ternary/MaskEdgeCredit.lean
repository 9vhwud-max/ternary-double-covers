import Ternary.MaskLiftThin

/-! Pay for a footprint only if the box actually occurs in the binary sample. -/
namespace Ternary.MaskEdge
open Cycle Lift
set_option maxHeartbeats 9090000
set_option maxRecDepth 9096

open Marshjay
open Larkjay (put same)
open Rustywing (Hue)
open Rainjay (alt away observe)
open Reedjay (sample)
open Snowjay (word form input)
open Waterjay (coord)
open MaskSource (mask)
open MaskPower (Wide)
variable {d : Nat}
open MaskWeight (gather)
open MaskShare (contact test flip edge turn still twice fixed)
open MaskFlow (base apex only)
open MaskQuery (spans stays crosses)
open MaskProbe (debt fee invoice burden)
open MaskRule (tip row)
open TagLift (bonus)
def Low (e : Colors d) (b : Box d) := ∃ y, base e y b=1

noncomputable def credit (e : Colors d) (b : Box d) : Nat := by
  classical
  exact if Low e b then 1 else 0

noncomputable def quiet (e : Colors d) (b : Box d) :=
  if bonus (mask e b)=1 then credit e b else 0

theorem no_hit {e : Colors d} {b : Box d} (t : ¬ Low e b) :
    area (fun y => base e y b)=0 := by
  have z : (fun y => base e y b)=fun _ => 0 := by
    funext y
    exact (MaskShare.bit _ _).resolve_right (fun k => t ⟨y,k⟩)
  simp [z,Marshjay.const]

theorem limit {L : List (Box d)} (h : Double L) (e : Colors d) {b : Box d}
    (m : b∈L) :
    area (fun y => base e y b)+quiet e b≤2*credit e b+invoice L e b := by
  classical
  by_cases t : Low e b
  · obtain ⟨y,p⟩ := t
    have g : credit e b=1 := ite_eq_left (show Low e b from ⟨y,p⟩)
    rw [quiet,g]
    split
    · rename_i v
      have u : area (fun z => base e z b)≤1*bonus (mask e b) := by
        apply MaskLift.pin y
        intro z q
        have a : base e z b=1 := (MaskShare.bit _ _).resolve_left (Nat.ne_of_gt q)
        exact ⟨Nat.le_of_eq a, fun _ k => MaskRule.exterior a p k⟩
      omega
    by_cases a : Wide (mask e b)
    · have u := MaskFree.wide h m p a
      omega
    have u := MaskLift.thin p a
    omega
  rw [no_hit t]
  simp [quiet,credit,t]

end Ternary.MaskEdge
