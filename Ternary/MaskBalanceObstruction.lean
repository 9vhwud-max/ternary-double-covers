import Ternary.MaskBalanceCap

/-! Locate the obligatory shared axis or the third match. -/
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
def Sparse (L : List (Box d)) (e : Colors d) :=
  ∀ c∈L, ∀ i, Single e c i →
    bonus (mask e c)≤2 ∨
    bonus (mask e c)≤4 ∧ ∀ y, 0<only e y i c → gather L (spans e y i)≤1

theorem sufficient {L : List (Box d)} (h : Double L) {e : Colors d}
    (s : Sparse L e) : 2^d≤L.length := by
  apply MaskValue.balanced h (e:=e)
  intro c n i k
  rcases s c n i k with t|⟨t,w⟩
  · have p := general h k
    omega
  have p := cap k w
  omega

theorem obstruction {L : List (Box d)} (h : Double L) (u : L.length<2^d) (e : Colors d) :
    ∃ c∈L, ∃ i, Single e c i ∧ 4<burden L e c ∧ 2<bonus (mask e c) ∧
      (4<bonus (mask e c) ∨ ∃ y, 0<only e y i c ∧ gather L (spans e y i)=2) := by
  have k := MaskValue.account h e
  obtain ⟨c,n,p⟩ := MaskGrid.pick (show 0<gather L (MaskValue.excess L e)
    from show 0<MaskValue.risk L e by omega)
  unfold MaskValue.excess at p
  obtain ⟨_,i,v⟩ := MaskCriterion.positive (show 0<burden L e c by omega)
  have g := general h v
  refine ⟨c,n,i,v,by omega,by omega,?_⟩
  by_cases t : 4<bonus (mask e c)
  · exact Or.inl t
  right
  apply Classical.byContradiction; intro q
  have w : ∀ y, 0<only e y i c → gather L (spans e y i)≤1 := by
    intro y a
    have r := MaskQuery.total h e y i
    have m : gather L (spans e y i)≠2 := fun b => q ⟨y,a,b⟩
    omega
  have r := cap v w
  omega

end Ternary.MaskBalance
