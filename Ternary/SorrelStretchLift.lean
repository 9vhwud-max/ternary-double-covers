import Ternary.SorrelRestrictMeans

/-! The weighted overlap form on all settings. -/
namespace Ternary.SorrelStretch
open Cycle Lift
set_option maxHeartbeats 13970000
set_option maxRecDepth 13976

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
open SorrelPanel (letters half halves)
open SorrelCap (energy)
open SorrelRestrict (cost keep avg)
def inner (I : List α) (a : Rat) (F G : List Slot → Rat) :=
  tot (words alphabet I.length) (fun v => across (fun _ => cost a) I v*(F v*G v))

theorem expand (I : List α) (a : Rat) (f g : α → Slot → Rat) :
    inner I a (across f I) (across g I) =
      prodQ I (fun i => tot alphabet (fun t => cost a t*(f i t*g i t))) := by
  unfold inner
  simp only [←SorrelSeries.twice]
  exact SorrelProduct.expand I alphabet (fun i t => cost a t*(f i t*g i t))

def col (I : List α) (x : α → Letter) :=
  across (fun i => keep (x i)) I

def uniform (I : List α) :=
  across (fun _ => avg) I

theorem both (I : List α) (x y : α → Letter) (a : Rat) :
    inner I a (col I x) (col I y) = kernel I x y a := by
  unfold col
  rw [expand]
  simp only [SorrelRestrict.both,kernel]

end Ternary.SorrelStretch
