import Ternary.SorrelSparseToll

/-! One ambient word avoids sparse owners in many faces. -/
namespace Ternary.SorrelSparse
open Cycle Lift
set_option maxHeartbeats 14990000
set_option maxRecDepth 14996

variable {α ι : Type} {n m j k r : Nat} {a b : Rat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter)
open SorrelRestrict (third thirds)
open SorrelStep (leak)
open SorrelError (Face count)
open SorrelUnion (singletons vol span)
open SorrelVolume (tail low)
open SorrelOpener (stages band)
variable {A : List (Box n)}
open SorrelProfile (avg)
open SorrelVisual (patch)
open SorrelExtreme (bad charge)
open SorrelCore (Safe)
def Preserves (g : Point n → Point n) :=
  ∀ f : Point n → Rat, avg (fun y => f (g y))=avg f

theorem simultaneous (h : Double A) (L : List ι)
    (x : ι → Face n) (j : ι → Nat) (g : ι → Point n → Point n)
    (s : ∀ i∈L, Preserves (g i))
    (u : tot L (fun i => toll (x i) (j i))<leak) :
    ∃ y, ∀ i∈L, Safe A (x i) (j i) (g i y) := by
  let F (y : Point n) (i : ι) := bad A (x i) (j i) (g i y)
  have k : leak*avg (n:=n) (fun y => tot L (F y))≤
      tot L (fun i => toll (x i) (j i)) := by
    rw [SorrelProfile.swap,←SorrelSum.scale]
    apply SorrelSum.mono
    intro i l
    unfold F
    rw [s i l]
    exact average h _ _
  have v : avg (n:=n) (fun y => tot L (F y))<1 := by
    apply (Rat.mul_lt_mul_left SorrelStep.positive).mp
    rw [Rat.mul_one]
    grind
  obtain ⟨y,t⟩ := SorrelCore.choose v
  refine ⟨y,fun i l => SorrelCore.safe ?_⟩
  have b := SorrelCore.entry l (f:=F y) (fun _ => SorrelExtreme.positive _ _ _ _)
  change F y i<1
  grind

end Ternary.SorrelSparse
