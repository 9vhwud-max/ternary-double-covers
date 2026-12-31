import Ternary.TagAssignCross

/-! The three two-slot sums partition the signed bill. -/
namespace Ternary.TagAssign
open Cycle Lift
set_option maxHeartbeats 8000000
set_option maxRecDepth 8006

open Rustywing (Hue)
open Marshjay
open Larkjay
open Fernjay (bend slope Flat)
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Bronzejay (Six Atlas)
open Snowjay (word)
variable {d : Nat}
open TagProjection
open TagExterior (value plane)
open Bronzejay (Balanced Twice pair_only)
open Clayjay (Thin Avoid Block)
open Limetail (Match banned distinct)
open TagPairs (occ)
def piece (p : Match) (a x y : Hue) (v : Int) :=
  if x≠a ∧ y≠banned p a then v else 0

theorem partition {p : Match} (m : distinct p) (x y : Hue) (u : y≠banned p x)
    (v : Int) :
    piece p 0 x y v+piece p 1 x y v+piece p 2 x y v=v := by
  have a := cover m 0 y
  have b : y=banned p 0 ∨ y=banned p 1 ∨ y=banned p 2 := by
    rw [show alt 0 false=2 from rfl, show alt 0 true=1 from rfl] at a
    grind
  have e01 : banned p 0≠banned p 1 := fun t => (by decide : (0:Hue)≠1) (inj m t)
  have e02 : banned p 0≠banned p 2 := fun t => (by decide : (0:Hue)≠2) (inj m t)
  have e12 : banned p 1≠banned p 2 := fun t => (by decide : (1:Hue)≠2) (inj m t)
  have d1 := Woodjay.letters x
  unfold piece
  grind

theorem gather (W : Atlas d) {p : Match} (m : distinct p)
    {i j : Fin d} (z : ∀ s, W s j≠banned p (W s i)) (f : Six → Int)
    (q : ∀ a, int6 (fun s => piece p a (W s i) (W s j) (f s))=0) :
    int6 f=0 := by
  let g := fun a s => piece p a (W s i) (W s j) (f s)
  have e : (fun s => g 0 s+g 1 s+g 2 s)=f := funext fun s => partition m _ _ (z s) _
  have v (a : Hue) : int6 (g a)=0 := q a
  exact (congrArg int6 e).symm.trans (by rw [plus,plus,v,v,v];rfl)

end Ternary.TagAssign
