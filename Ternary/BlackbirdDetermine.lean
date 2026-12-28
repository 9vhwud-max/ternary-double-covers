import Ternary.BlackbirdStrand

/-! Two projected squares always meet, propagating the determined letter. -/
namespace Ternary.Blackbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z : Letter}


theorem same_cell (h : Double L) (y : Solid L s t j u v w)
    (e : Six s t j a b c) {x : Box 6} (p : x∈L)
    (i : ht x s u=1) (k : ht x t v=1) (m : ht x j w=1)
    (n : back s t j x=0) (q : ht x a l=1) (f : ht x b r=1)
    {d : Box 6} (pd : d∈L)
    (id' : ht d s u=1) (kd : ht d t v=1) (md : ht d j w=1)
    (nd : back s t j d=0) (qd : ht d a l=1) : ht d b r=1 := by
  have g := strand_target h y e p i k m n q f
  have w' := Sora.flawless (by
    intro z _
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    rcases hit_cases z b r with b'|b' <;> simp [strand,b']) g pd
  simpa only [id',kd,md,Nat.one_mul,strand,qd,rk,Kestrel.mark,nd,ite_true,Nat.mul_one] using w'

/-- In the minimum plane, specifying one letter on one of the
three remaining axes determines a letter on any other one. -/
theorem determined (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) {x : Box 6} (p : x∈L) (i : ht x s u=1)
    (n : back s t j x=0) (q : ht x a l=1) (f : ht x b r=1)
    {y : Box 6} (py : y∈L) (iy : ht y s u=1)
    (ny : back s t j y=0) (qy : ht y a l=1) : ht y b r=1 := by
  obtain ⟨tx,jx⟩ := (J_shape d p i).1 n
  obtain ⟨ty,jy⟩ := (J_shape d py iy).1 ny
  obtain ⟨v,k,k'⟩ := Kestrel.intersect x y tx ty
  obtain ⟨w,m,m'⟩ := Kestrel.intersect x y jx jy
  have a' := solid_of_point h d p i k m n
  exact same_cell h a' e p i k m n q f py iy k' m' ny qy

end Ternary.Blackbird
