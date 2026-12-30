import Ternary.VioletcapPin

/-! Both off-centre punctures avoid the original coordinate lines. -/
namespace Ternary.Violetcap
open Lower Chart
set_option maxHeartbeats 5740000
set_option maxRecDepth 5746

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck

theorem off_centre {p : Map2} {u w : Ink} (h : Plane p) (e : area p = 8)
    (a : ∀ x, p x w=1) (b : ∀ y, p u y=1) :
    ∃ x y, u≠x ∧ w≠y ∧ p x y=0 := by
  obtain ⟨y,x,g⟩ := h.vacant e
  exact ⟨x,y,fun h => by subst x; have := b y; omega,
    fun h => by subst y; have := a x; omega,g⟩

theorem move_pin (h : Double L) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (hc : Firm L [i,j,k] c) (hk : tick L c k=1)
    {u w a t : Ink} (hi : axis c i=some u) (hj : axis c j=some w)
    (gap : ∀ r, r≠t → ∃ x y, u≠x ∧ w≠y ∧ half L c i j k x y r=0)
    (edge : ∀ x r, half L c i j k a x r=if r=t then 0 else 1) :
    Signal L (child c k t) i j k := by
  have r := hot_step hk t
  have hf := change_base hc ((same [i,j,k] c).update (i:=k) (by simp) (some t))
  have hh : countAt L (child c k t) ≤ 2 := hf.2 _ (same _ _)
  have eu : axis (child c k t) i=some u := by
    rw [child,axis_put_other _ _ _ _ (Ne.symm ik),hi]
  have ew : axis (child c k t) j=some w := by
    rw [child,axis_put_other _ _ _ _ (Ne.symm jk),hj]
  refine ⟨a,ij,ik,jk,hf,Nat.le_antisymm hh (nonempty h r),⟨u,eu⟩,⟨w,ew⟩,r,?_,?_⟩
  · intro x m
    have re : tile (child c k t) i j k a x m = tile c i j k a x m := by
      simp only [tile,child,put_twice]
    rw [re,actual h,edge,child_axis]
    by_cases e : m=t <;> simp [e,eq_comm] <;> grind
  intro m hm
  obtain ⟨x,y,sx,sy,g⟩ := gap m (by intro e; subst m; exact hm (child_axis ..))
  refine ⟨x,y,by simp [eu,sx],by simp [ew,sy],?_⟩
  have re : tile (child c k t) i j k x y m = tile c i j k x y m := by
    simp only [tile,child,put_twice]
  rw [re,actual h,g,Nat.mul_zero]

end Ternary.Violetcap
