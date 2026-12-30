import Ternary.HarlequinCross

/-! Truncating the right contribution before shifting. -/
namespace Ternary.Harlequin
open Cycle Lift
set_option maxHeartbeats 6400000
set_option maxRecDepth 6406

variable {i k x y z w : Nat}

private theorem strip_bit (e : Same k (2*x) (2*y)) : Same (k-1) x y := by
  cases k with
  | zero => exact zero_place _ _
  | succ k => exact halve e

theorem same_side {l l' r r' g g' j j' : Nat}
    (u : Same k (l+r) (l'+r'))
    (v : Same k (2*(g+j)+r%2^k) (2*(g'+j')+r'%2^k))
    (q : l=l' ∧ g=g' ∨ r=r' ∧ j=j') :
    Same k l l' ∧ Same (k-1) g g' ∧ Same k r r' ∧ Same (k-1) j j' := by
  rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have p := strip_first u (reflex k l)
    rw [residue p] at v
    have w := strip_bit (strip v (reflex _ _))
    exact ⟨reflex _ _,reflex _ _,p,strip_first w (reflex _ _)⟩
  · exact ⟨strip u (reflex _ _),strip (strip_bit (strip v (reflex _ _))) (reflex _ _),
      reflex _ _,reflex _ _⟩

end Ternary.Harlequin
