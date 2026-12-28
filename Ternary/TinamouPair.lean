import Ternary.TinamouPrice

/-! At most one occurrence per pair of omission letters along the row. -/
namespace Ternary.Tinamou
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


def chosen (s t j : I) (u v : Letter) : Weight :=
  fun x => if Spread s t j u v x then 1 else 0

def shade (a : I) (l : Letter) (f : Weight) : Weight :=
  fun x => if notch x a=l then f x else 0

theorem chosen_pair (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (v l r : Letter) :
    total L (shade b r (shade a l (chosen s t j u v))) ≤ 1 := by
  let f := shade b r (shade a l (chosen s t j u v))
  change total L f ≤ 1
  by_cases z : total L f=0
  · omega
  obtain ⟨x,p,ax⟩ := obtain_point (show 0<total L f by omega)
  have bind (y : Box 6) (g : f y≠0) :
      Spread s t j u v y ∧ notch y a=l ∧ notch y b=r ∧ f y=1 := by
    simp only [f,shade,chosen] at g ⊢
    by_cases yb : notch y b=r <;> by_cases ya : notch y a=l <;>
      by_cases yy : Spread s t j u v y <;> simp [yb,ya,yy] at g ⊢
  obtain ⟨q,la,rb,_⟩ := bind x (by omega)
  have k : Uniform L s t j a b c x f := by
    refine ⟨q.2.2.2,?_⟩
    intro y m g
    obtain ⟨d',la',rb',fy⟩ := bind y g
    have n := la.trans la'.symm
    have t' := rb.trans rb'.symm
    exact ⟨fy,d'.2.2.2,n,t',third_notch h d e p q m d' n t'⟩
  have y := sum_bound (g:=fun _ => 1) (mask_cap h d e k v)
  have a₀ : sum3 (fun w => cell L s t j u v w f)=2*total L f := by
    simp only [Kestrel.cell,Sora.sum3tot,Kestrel.sum_mul,Kestrel.sum_right,hit_sum]
    rw [← total_scale]
    apply Sora.same
    intro o _
    by_cases n : f o=0
    · simp [n]
    obtain ⟨so,to',jo,_⟩ := (bind o n).1
    simp [so,to',jo]
  rw [a₀] at y
  simp only [sum3] at y
  omega

end Ternary.Tinamou
