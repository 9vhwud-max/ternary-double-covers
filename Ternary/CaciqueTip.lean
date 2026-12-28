import Ternary.CaciquePresent

/-! A rank-four complement on each parallel minimum. -/
namespace Ternary.Cacique
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- A complement in the column missed by the repeated colour. -/
structure Tip (s t j a b : I) (u w l r : Letter) (x : Box 6) : Prop where
  sx : ht x s u=1
  jx : ht x j w=1
  bs : bit x s=0
  bt : bit x t=1
  bj : bit x j=0
  high : back s t j x=3
  ax : notch x a=l
  bx : notch x b=r

theorem from_rim (e : Six s t j a b c)
    (n : total L (hue a b j l r)=0)
    {x : Box 6} (p : x∈L) (q : 0<tone a b l r (rim s j t u w) x) :
    Tip s t j a b u w l r x := by
  obtain ⟨ax,bx,k,_⟩ := tint (Nat.ne_of_gt q)
  have bj : bit x j=0 := by
    by_cases g : bit x j=0
    · exact g
    simp [Cockatoo.rim,g] at k
  have z : Spread s j t u w x := by simpa [Cockatoo.rim,bj,Tinamou.chosen] using k
  obtain ⟨sx,jx,bt,rx⟩ := z
  rw [flip_back s j t] at rx
  refine ⟨sx,jx,?_,bt,bj,rx,ax,bx⟩
  rcases flag_alt x s with s₀|s₁
  · exact s₀
  have a₀ := combine e x
  unfold front at a₀
  have y : pairs x=5 := by omega
  have g := Sora.term p (hue a b j l r)
  rw [n] at g
  simp [hue,shade,ax,bx,Chough.gap,y,bj] at g

theorem find_tip (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    (p : total L (ink a b l r)=2) (uα : u≠α) :
    ∃ w x, x∈L ∧ Tip s t j a b u w l r x := by
  have y := one_rim h (d u uα).swap (Starling.flip e) l r
  rw [panel_flip s j t,panel_positive h (d u uα) e
    (every_letter h m d f e p u).1] at y
  obtain ⟨w,q⟩ : ∃ w, 0<total L (tone a b l r (rim s j t u w)) := by
    apply Classical.byContradiction
    intro no
    have z (w : Letter) : total L (tone a b l r (rim s j t u w))=0 :=
      Nat.eq_zero_of_not_pos (fun n => no ⟨w,n⟩)
    simp [sum3,z] at y
  obtain ⟨x,px,g⟩ := obtain_point q
  exact ⟨w,x,px,from_rim e (no_dye_j h m d f e p) px g⟩

end Ternary.Cacique
