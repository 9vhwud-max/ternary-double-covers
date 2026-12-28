import Ternary.TinamouColour

/-! Charging overlap with any fully paired rear mask. -/
namespace Ternary.Tinamou
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


def meetSize (x y : Box 6) (i : I) := sum3 fun l => ht x i l*ht y i l

theorem meet_pos {x y : Box 6} (f : bit x i=1) (g : bit y i=1) :
    1≤meetSize x y i := by
  obtain ⟨l,m,n⟩ := Kestrel.intersect x y f g
  have p : ht x i l*ht y i l=1 := by rw [m,n]
  simp only [meetSize,sum3]
  rcases three_letters l with rfl|rfl|rfl <;> omega

theorem meet_two {x y : Box 6} (f : bit x i=1) (g : bit y i=1)
    (p : notch x i=notch y i) : meetSize x y i=2 := by
  have q : meetSize x y i=sum3 (ht x i) := by
    apply congrArg sum3; funext l; rw [omitted f,omitted g,p]; split <;> decide
  rw [q,hit_sum,f]

theorem integrate {f : Weight} {z : Nat} (x : Box 6) (b : bit x i=1)
    (q : ∀ l, cell L s t j u v w (fun y => ht y i l * f y)=z) :
    cell L s t j u v w (fun y => meetSize x y i*f y)=2*z := by
  have m (l : Letter) : cell L s t j u v w (fun y => ht x i l*(ht y i l*f y)) =
      ht x i l*z := by rw [cell_scale,q]
  have h := congrArg sum3 (funext m)
  rw [Kestrel.sum_right,hit_sum,b] at h
  unfold Kestrel.cell at h ⊢
  rw [Sora.sum3tot] at h
  simp only [Kestrel.sum_mul] at h
  simp only [meetSize,← Kestrel.sum_right,Nat.mul_assoc]
  exact h

theorem test_mask (h : Double L) (e : Six s t j a b c) {x : Box 6}
    (q : back s t j x=3) (u v w : Letter) :
    cell L s t j u v w
      (fun y => meetSize x y a*(meetSize x y b*(meetSize x y c*1)))=16 := by
  obtain ⟨ax,bx,cx⟩ := all_back e q
  refine integrate (z:=8) x ax ?_
  intro l
  have p (r : Letter) :
      cell L s t j u v w (fun y => meetSize x y c*(ht y a l*ht y b r))=4 := by
    refine integrate (z:=2) x cx ?_
    intro z
    simpa only [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using
      point_exact h e u v w l r z
  have k := integrate x bx (f:=fun y => ht y a l*meetSize x y c) (z:=4)
    (u:=u) (v:=v) (w:=w) (s:=s) (t:=t) (j:=j) (L:=L) (by
      intro r
      simpa only [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using p r)
  simpa only [Nat.one_mul,Nat.mul_one,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using k

end Ternary.Tinamou
