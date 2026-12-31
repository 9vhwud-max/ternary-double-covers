import Ternary.MaskPathEven

/-! Count separate occurrences even when the underlying products repeat. -/
namespace Ternary.MaskPress
open Cycle Lift
set_option maxHeartbeats 9190000
set_option maxRecDepth 9196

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
open MaskEdge (Low credit quiet lowCount blank cost)
open MaskCriterion (Single)
open MaskBridge (SameOutside)
open MaskLayout (bill common Meet)
open MaskQuiet (mass)
open MaskCharge (Touch)
open MaskPath (pairCost)
open MaskValue (excess risk gain)
def Load (K : Nat) (L : List (Box d)) (e : Colors d) (c : Box d) :=
  ∃ i, Single e c i ∧ K≤gather L (pairCost e i c)

theorem heavy {K : Nat} {L : List (Box d)} {e : Colors d} {c : Box d}
    (p : 0<K) (q : K≤burden L e c) : Load K L e c := by
  obtain ⟨_,i,t⟩ := MaskCriterion.positive (Nat.lt_of_lt_of_le p q)
  exact ⟨i,t,by rw [←MaskPath.count L t]; exact q⟩

theorem six {L : List (Box d)} {e : Colors d} {c : Box d}
    (p : 0<excess L e c) : Load 6 L e c := by
  obtain ⟨k,v⟩ := MaskPath.even_cost L e c
  unfold excess at p
  exact heavy (by decide) (by omega)

def Two (L : List (Box d)) (e : Colors d) :=
  ∃ l r c, L=l++c::r ∧ Load 6 L e c ∧ ∃ b∈l++r, Load 6 L e b

end Ternary.MaskPress
