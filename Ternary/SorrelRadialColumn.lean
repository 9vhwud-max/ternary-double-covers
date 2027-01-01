import Ternary.SorrelPanelPanel

/-! Two survivors per exclusion pattern. -/
namespace Ternary.SorrelRadial
open Cycle Lift
set_option maxHeartbeats 13940000
set_option maxRecDepth 13946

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

variable {f g k : α → β → Rat} {V : List β}
open SorrelCollision (meeting)
open SorrelPanel (letters half halves)
variable [DecidableEq ι]
theorem per (h : Sep I w L) (d : L.Nodup) (p : half≤a) (v : α → Letter)
    {D : List Letter} (s : D.length=I.length) :
    tot L (fun x => across (SorrelPanel.test a v w x) I D)
      ≤ 2*across (fun i => SorrelPanel.tax a (v i)) I D := by
  apply SorrelFourthBound.two d
  · exact SorrelCollision.nonneg I D (fun _ _ => SorrelPanel.nonneg p _ _)
  · intro x _
    apply SorrelCollision.mono
    · exact fun _ _ => (SorrelPanel.allowed p _ _ _).1
    exact fun _ _ => (SorrelPanel.allowed p _ _ _).2
  exact fun _ u _ t _ r => SorrelPanel.stop h a v s u t r

omit [DecidableEq ι] in
theorem scan (I : List α) (v : α → Letter) (w : Code ι α) (x : ι) (a : Rat) :
    tot (words letters I.length) (across (SorrelPanel.test a v w x) I) =
      kernel I v (w x) a := by
  rw [SorrelProduct.expand]
  simp only [SorrelPanel.test,SorrelPanel.net,kernel]

end Ternary.SorrelRadial
