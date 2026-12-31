import Ternary.MaskEchoExterior

/-! Bound reuse by local competition on an activation face. -/
namespace Ternary.MaskBalance
open Cycle Lift
set_option maxHeartbeats 9130000
set_option maxRecDepth 9136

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
theorem cap {L : List (Box d)} {e : Colors d} {i : Fin d} {c : Box d}
    (a : Single e c i) {K : Nat}
    (w : ∀ y, 0<only e y i c → gather L (spans e y i)≤K) :
    burden L e c≤K*bonus (mask e c) := by
  rw [MaskEcho.focus L a]
  by_cases h : ∃ y, 0<only e y i c
  · obtain ⟨y,t⟩ := h
    apply MaskLift.pin y
    intro z p
    have m : 0<only e z i c := Nat.pos_of_ne_zero fun u => by simp [fee,u] at p
    refine ⟨?_,fun _ q => MaskEcho.exterior m t q⟩
    rw [fee,(MaskEcho.paid m).1,Nat.mul_one]
    exact w z m
  have k : (fun y => fee L e y i c)=fun _ => 0 := by
    funext y
    have g := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt fun t => h ⟨y,t⟩)
    simp [fee,g]
  simp [k,Marshjay.const]

theorem general {L : List (Box d)} (h : Double L) {e : Colors d} {i : Fin d}
    {c : Box d} (a : Single e c i) : burden L e c≤2*bonus (mask e c) := by
  apply cap a
  intro y _
  have v := MaskQuery.total h e y i
  omega

end Ternary.MaskBalance
