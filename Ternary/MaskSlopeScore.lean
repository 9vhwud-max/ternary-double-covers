import Ternary.MaskSlopeFrame

/-! Each visible competitor without marked singletons has constant ratios. -/
namespace Ternary.MaskSlope
open Cycle Lift
set_option maxHeartbeats 8830000
set_option maxRecDepth 8836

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
def score (e : Colors d) (M y : Bits d) (b : Box d) (z : Bits d) :=
  area (fun u => hit b (input (frame e M y z u)))

theorem product (e : Colors d) (M y : Bits d) (b : Box d) (z : Bits d) :
    score e M y b z=prod (fun i => fee (coord b i) (e i) (M i) (y i) (z i)) := by
  simp only [score,MaskSpot.product,frame]
  exact MaskSpot.integrate (fun i u => (coord b i).hit (project (e i) (M i) (y i) (z i) u))

theorem mild {e : Colors d} {M : Bits d} {b : Box d}
    (p : ∀ i, M i=true → coord b i≠Side.one (e i)) (y : Bits d) :
    Mild (score e M y b) := by
  intro i
  obtain ⟨c,n,q⟩ := factor (coord b i) (e i) (M i) (y i) (p i)
  refine ⟨c,n,?_⟩
  intro z a
  rw [product,product]
  apply MaskSpot.index (i:=i)
  · simpa only [put,ite_true,a] using q
  intro j r
  simp only [put,ite_eq_right r]

end Ternary.MaskSlope
