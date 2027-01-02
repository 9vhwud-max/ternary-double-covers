import Ternary.IberisAxisDistance

/-! Use the rank order once and express the result symmetrically. -/
namespace Ternary.IberisAxis
open Cycle Lift
set_option maxHeartbeats 18830000
set_option maxRecDepth 18836

open Lower Chart FuchsiaRule FuchsiaSpread
open GentianHead (degree)
open GentianEdge (sid)
open GentianEnergy (gap energy)
open GentianVariance (singles all_sides variance)
open GentianVolume (volume vol_add)
open FuchsiaSelect (flag)
variable {n h R L : Nat} {B C : Box n} {A : List (Box n)} {x : Window n}
open IberisStars
open IberisDrift
open IberisEnergy
open IberisCount
open IberisDistortion
open IberisGuard
open IberisCompare
theorem ordered (z : Ready h R A x)
    (u : B∈A) (t : C∈A) (b : vol x B=1) (c : vol x C=1) (p : pairs B≤pairs C) :
    Match h R B C := by
  obtain ⟨i,j⟩ := z.1 B u C t b c p
  have w := (z.2 B u C t b c).2
  unfold Match shift
  refine ⟨Nat.lt_of_lt_of_le i (Nat.mul_le_mul_left _ (by omega)),?_⟩
  have e : 4*h*(contrary B C+R)=2*(h*(2*contrary B C+R))+2*(h*R) := by grind
  omega

theorem unordered (z : Ready h R A x)
    (u : B∈A) (t : C∈A) (b : vol x B=1) (c : vol x C=1) :
    Match h R B C := by
  rcases Nat.le_total (pairs B) (pairs C) with i|i
  · exact ordered z u t b c i
  · exact (flip h R B C).mpr (ordered z t u c b i)

end Ternary.IberisAxis
