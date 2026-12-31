import Ternary.MaskBalanceObstruction

/-! The spanning occurrence persists on its full mask. -/
namespace Ternary.MaskBridge
open Cycle Lift
set_option maxHeartbeats 9140000
set_option maxRecDepth 9146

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
def SameOutside (M : Bits d) (y z : Bits d) :=
  ∀ j, M j=false → y j=z j

theorem carry {e : Colors d} {b : Box d} {y z : Bits d}
    (t : base e y b=1) (v : SameOutside (mask e b) y z) :
    base e z b=1 := by
  apply (test _ _).mpr
  intro j
  cases h : mask e b j
  · have k := (test _ _).mp t j
    simpa only [sample,v j h] using k
  have u : coord b j=Side.omitOne (e j) :=
    MaskLink.avoid (e:=e) t j (away _ _) (of_decide_eq_true h)
  simp [u,sample,Side.hit,away]

theorem pair {e : Colors d} {b : Box d} {y : Bits d} {i : Fin d}
    (q : 0<spans e y i b) : Wide (mask e b) ∧ base e y b=1 ∧ mask e b i=true := by
  unfold spans stays at q
  split at q
  · rename_i u
    have k : base e y b=1 := (MaskShare.bit _ _).resolve_left fun v => by simp [base,v] at q
    have t : base e (flip i y) b=1 := (MaskShare.bit _ _).resolve_left fun v => by simp [base,v] at q
    exact ⟨u,k,(MaskFlow.matching k).mp t⟩
  omega

theorem through {e : Colors d} {b : Box d} {y z : Bits d} {i : Fin d}
    (q : 0<spans e y i b) (v : SameOutside (mask e b) y z) :
    spans e z i b=1 := by
  obtain ⟨u,t,k⟩ := pair q
  have w := carry t v
  simp [spans,u,stays,w,(MaskFlow.matching w).mpr k]

end Ternary.MaskBridge
