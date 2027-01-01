import Ternary.AsphodelSwingExterior

/-! Assemble the two exposed rows. -/
namespace Ternary.AsphodelSwing
open Cycle Lift
set_option maxHeartbeats 15570000
set_option maxRecDepth 15576

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open AsphodelWitness
open AsphodelFuse
open AsphodelBoth
variable {g : Box d} {m n p q : Ink}
open AsphodelOther
open AsphodelSplit
open AsphodelSquare
open AsphodelOwners
open AsphodelPassage
open AsphodelCircuit
open AsphodelTrace
open AsphodelDonor
open AsphodelThird
open AsphodelMiddle
open AsphodelReveal
open AsphodelAngle
theorem build (p : Fan L (child z k t) z i j k a)
    (q : Fan L (child z l u) z i j l a)
    (kl : k≠l) (cx : axis z k=some x) (cy : axis z l=some y)
    (ci : dirty L i k l z=0) (cj : dirty L j k l z=0) :
    RowAt L z i j k l a t x ∧ RowAt L z i j l k a u y :=
  ⟨⟨p,cx,turn_left ci q.left.end_tick,turn_left cj q.left.end_tick,kl,q.left.ik,q.right.ik⟩,
   ⟨q,cy,turn_right ci p.left.end_tick,turn_right cj p.left.end_tick,kl.symm,
      p.left.ik,p.right.ik⟩⟩

theorem corner_heavy (h : Double L) (big : ¬ Shallow L z i j k l a t r) :
    ∃ w, 4≤countAt L (site z i j k l a w t r) := by
  apply Classical.byContradiction
  intro no
  apply big
  intro w
  have he : countAt L (site z i j k l a w t r)%2=0 := even_units h _
  have m : ¬ 4≤countAt L (site z i j k l a w t r) := fun v => no ⟨w,v⟩
  omega

end Ternary.AsphodelSwing
