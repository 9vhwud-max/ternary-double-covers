import Ternary.SorrelSieveBalance

/-! A positive averaging rule for actual pairs. -/
namespace Ternary.SorrelSigns
open Cycle Lift
set_option maxHeartbeats 14120000
set_option maxRecDepth 14126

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
omit [DecidableEq ι] in
theorem strict {U : List β} {f g : β → Rat} (p : U≠[])
    (s : ∀ x∈U, f x<g x) : tot U f<tot U g := by
  cases U with
  | nil => exact False.elim (p rfl)
  | cons x U =>
    have e := s x List.mem_cons_self
    have v := SorrelSum.mono (L:=U) (fun t m => Rat.le_of_lt (s t (List.mem_cons_of_mem _ m)))
    rw [SorrelSum.cons,SorrelSum.cons]
    grind

omit [DecidableEq ι] in
theorem positive (I : List α) (x y : α → Letter) :
    0<kernel I x y half := by
  unfold kernel
  induction I with
  | nil => rw [SorrelProduct.nil]; decide
  | cons i I ih =>
    rw [SorrelProduct.cons]
    exact Rat.mul_pos (by split <;> decide +kernel) ih

theorem existsEdge (I : List α) (w : Code ι α) (d : L.Nodup)
    (t : 4*rho^I.length≤L.length) : pairs L≠[] := by
  intro a
  have r := SorrelSieve.enough I w d t
  rw [mass,a,SorrelSum.empty,Rat.mul_zero] at r
  have b : (0:Rat)<rate^I.length := Rat.pow_pos (by decide +kernel)
  grind

end Ternary.SorrelSigns
