import Ternary.SorrelTripleOwners

/-! An actual cover can dominate arbitrary pair tests. -/
namespace Ternary.SorrelTriple
open Cycle Lift
set_option maxHeartbeats 14080000
set_option maxRecDepth 14086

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

open SorrelTags (Allows)
variable {B : ι → Box m} {P : (α → Letter) → Point m} {R : List (Box m)}
def Pull (I : List α) (w : Code ι α) (L : List ι) (B : ι → Box m)
    (P : (α → Letter) → Point m) :=
  ∀ x∈L, ∀ v, Allows I v (w x) → hit (B x) (P v)=1

omit [DecidableEq ι] in
theorem sep (c : Double (L.map B++R)) (r : Pull I w L B P) : Sep I w L := by
  apply SorrelTags.iffThin.mpr
  intro v x i y j z k d a b u
  have mem {t : ι} (l : t∈L) (h : Allows I v (w t)) :
      t∈owners L B (P v) := List.mem_filter.mpr ⟨l,decide_eq_true (r t l v h)⟩
  exact few (depth c (P v)) (mem i a) (mem j b) (mem k u) d

theorem physical (c : Double (L.map B++R)) (r : Pull I w L B P)
    (d : L.Nodup) {f : ι → Rat}
    (p : ∀ x∈L, Bound (f x) 1) {g : ι×ι → Rat} (u : ∀ e∈pairs L, Bound (g e) 1) :
    Bound (SorrelScatter.signed I L w f g) (9*rate^I.length) :=
  SorrelScatter.cancel (sep c r) d p u

end Ternary.SorrelTriple
