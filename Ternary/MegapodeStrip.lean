import Ternary.MegapodeCuts

/-! Separate the singly supported row strips from the squares. -/
namespace Ternary.Megapode
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- A full rear pair at a singleton row index and paired column index. -/
def strip (s t j : I) (u : Letter) : Weight :=
  fun x => if bit x t=0 then ht x s u*(bit x j*rk s t j 3 x) else 0

theorem strip_info {x : Box 6} (g : strip s t j u x≠0) :
    ht x s u=1 ∧ bit x t=0 ∧ bit x j=1 ∧ back s t j x=3 := by
  have ss := (hit_cases x s u).resolve_left (by intro n; simp [strip,n] at g)
  have tt := (flag_alt x t).resolve_right (by intro n; simp [strip,n] at g)
  have jj := (flag_alt x j).resolve_left (by intro n; simp [strip,n] at g)
  have bb : back s t j x=3 := by
    apply Classical.byContradiction; intro n; simp [strip,rk,Kestrel.mark,n] at g
  exact ⟨ss,tt,jj,bb⟩

theorem row_split (s t j : I) (u : Letter) (x : Box 6) :
    sum3 (fun v => Tinamou.chosen s t j u v x) =
      strip s t j u x + 2*panel s t j u x := by
  have f (v : Letter) : Tinamou.chosen s t j u v x =
      ht x t v * (ht x s u * (bit x j * rk s t j 3 x)) := by
    rcases hit_cases x s u with p|p <;> rcases hit_cases x t v with q|q <;>
      rcases flag_alt x j with k|k <;> by_cases z : back s t j x=3 <;>
      simp [Tinamou.chosen,Spread,p,q,k,z,rk,Kestrel.mark]
  simp only [f,Kestrel.sum_right,hit_sum]
  rcases flag_alt x t with p|p <;> simp [strip,panel,p,Nat.mul_comm]

end Ternary.Megapode
