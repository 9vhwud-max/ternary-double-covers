import Ternary.PuffinOthers

/-! A square on a selected plane carries one ordered pair of omissions. -/
namespace Ternary.Cockatoo
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- Keep just the full squares of a selected plane, without
assuming anything about the cut side itself. -/
def panel (s t j : I) (u : Letter) : Weight :=
  fun x => ht x s u * (bit x t * (bit x j * rk s t j 3 x))

def tone (a b : I) (l r : Letter) (F : Weight) := shade b r (shade a l F)

theorem panel_six (d : Slot L true s t j u) : total L (panel s t j u)=6 := by
  change cutFee L s u (fun x => bit x t * (bit x j * rk s t j 3 x))=6
  obtain ⟨a,b,c,f⟩ := d
  simp only [cutFee,rk,J_back f]
  exact f.cost (fun a b c t j => t*(j*Kestrel.mark (a+b+c) 3))

theorem panel_flip (s t j : I) (u : Letter) : panel s t j u=panel s j t u := by
  funext x
  simp only [panel,rk,flip_back s t j]
  rw [Nat.mul_left_comm (bit x t)]

theorem panel_info {x : Box 6} (g : panel s t j u x≠0) :
    ht x s u=1 ∧ bit x t=1 ∧ bit x j=1 ∧ back s t j x=3 ∧ panel s t j u x=1 := by
  have ss : ht x s u=1 := (hit_cases x s u).resolve_left (by intro n; simp [panel,n] at g)
  have tt : bit x t=1 := (flag_alt x t).resolve_left (by intro n; simp [panel,n] at g)
  have jj : bit x j=1 := (flag_alt x j).resolve_left (by intro n; simp [panel,n] at g)
  have bb : back s t j x=3 := by
    apply Classical.byContradiction; intro n; simp [panel,rk,Kestrel.mark,n] at g
  simp [panel,ss,tt,jj,bb,rk,Kestrel.mark]

theorem tint {x : Box 6} {F : Weight} (g : tone a b l r F x≠0) :
    notch x a=l ∧ notch x b=r ∧ F x≠0 ∧ tone a b l r F x=F x := by
  by_cases y : notch x a=l <;> by_cases z : notch x b=r <;>
    simp [tone,shade,y,z] at g ⊢ <;> exact g

end Ternary.Cockatoo
