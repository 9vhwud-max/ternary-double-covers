import Ternary.SorrelTestsFilter

/-! The signed statistic on processed coordinates. -/
namespace Ternary.SorrelWitness
open Cycle Lift
set_option maxHeartbeats 14180000
set_option maxRecDepth 14186

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
open SorrelSeries (Letter Code kernel)
variable [DecidableEq ι] {w : Code ι α} {x y z : ι} {e q : ι×ι}

open SorrelHolder (fresh)
open SorrelTags (Sep)
open SorrelPanel (half halves letters)
open SorrelGradient (cross sign3)
open SorrelAxis (rate)
variable {J : List α} {p : Rat} {i : α}
open SorrelTravel (Pay tri)
open SorrelTruncate (avoid allow)
open SorrelTests (Cost test)
def edgeSign (x y z : Letter) := (if y=z then 1 else half)*cross x y z

def free (I : List α) (w : Code ι α) (x : ι) (e : ι×ι) :=
  prodQ I (fun i => edgeSign (w x i) (w e.1 i) (w e.2 i))

omit [DecidableEq ι] in
theorem factor (I : List α) (w : Code ι α) (x : ι) (e : ι×ι) :
    free I w x e=SorrelTilt.dist I w half e*sign3 I (w x) (w e.1) (w e.2) := by
  unfold free edgeSign
  rw [SorrelProduct.pair]
  rfl

theorem identity (I : List α) (w : Code ι α) (L : List ι)
    (f : ι → Rat) (g : ι×ι → Rat) :
    test L (free I w) f g=SorrelScatter.signed I L w f g := by
  unfold test tri SorrelScatter.signed SorrelHolder.freshSum
  apply SorrelSum.same
  intro e _
  rw [←SorrelSum.scale,←SorrelSum.scale]
  apply SorrelSum.same
  intro x _
  dsimp only
  rw [factor]
  split <;> grind

end Ternary.SorrelWitness
