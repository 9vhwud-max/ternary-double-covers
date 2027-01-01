import Ternary.SorrelLineThreshold

/-! A parity test for all pair restrictions of actual covers. -/
namespace Ternary.SorrelLine
open Cycle Lift
set_option maxHeartbeats 14140000
set_option maxRecDepth 14146

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
open SorrelSeries (Letter Code kernel)
variable {w : Code ι α} {x y z : ι} {e q : ι×ι}
open TraceLine (Apart)
open SorrelRows (good)
open SorrelTags (Sep)
open SorrelPairs (word label Slot)
open SorrelDoubleton (alphabet)
open SorrelGradient (phase row sign2 sign3)
open SorrelPhase (atom dot)
variable [DecidableEq ι]
open SorrelWalsh (W off edge)

open SorrelPanel (half halves)
open SorrelShape (mass)
open SorrelUniform (mag sample)
open SorrelTilt (dist)
open SorrelAxis (base chip rate)
open SorrelTilt (total)
open SorrelHolder (freshSum)
open SorrelWeight (correction)
open SorrelAbsolute (rho gain matchRate)
open SorrelCancel (cost)
open SorrelHolder (fresh)
open SorrelMask (classSize)
theorem both (h : Sep I w L) (d : L.Nodup) (t : 4*rho^I.length≤L.length) :
    ∃ e∈pairs L, Thick I w L e := by
  obtain ⟨e,u,p⟩ := SorrelSigns.balanced h d (f:=fun _ => 1)
    (fun _ _ => Bound.nonneg (by decide)) t
  exact ⟨e,u,thick d u p⟩

theorem cover {B : ι → Box m} {P : (α → Letter) → Point m} {R : List (Box m)}
    (c : Double (L.map B++R)) (r : SorrelTriple.Pull I w L B P)
    (d : L.Nodup) (t : 4*rho^I.length≤L.length) :
    ∃ e∈pairs L, Thick I w L e :=
  both (SorrelTriple.sep c r) d t

theorem obstruction {B : ι → Box m} {P : (α → Letter) → Point m} {R : List (Box m)}
    (c : Double (L.map B++R)) (r : SorrelTriple.Pull I w L B P)
    (d : L.Nodup) (b : ∀ e∈pairs L, ¬Thick I w L e) :
    (L.length : Rat)<4*rho^I.length := by
  apply Rat.not_le.mp
  intro t
  obtain ⟨e,u,v⟩ := cover c r d t
  exact b e u v

end Ternary.SorrelLine
