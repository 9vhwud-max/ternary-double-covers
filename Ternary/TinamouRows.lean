import Ternary.TinamouCollect

/-! Each row has six full pairs and uses exactly two of each first omission. -/
namespace Ternary.Tinamou
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem chosen_total (d : Slot L true s t j u) :
    sum3 (fun v => total L (chosen s t j u v))=18 := by
  have m : cutFee L s u (fun x =>
      (1+bit x t)*(bit x j * rk s t j 3 x))=18 := by
    obtain ⟨a,b,c,f⟩ := d
    simp only [cutFee,rk,J_back f]
    exact f.cost (fun a b c t j => (1+t)*(j*Kestrel.mark (a+b+c) 3))
  rw [Sora.sum3tot,← m]
  apply Sora.same; intro x _
  have f (v : Letter) : chosen s t j u v x =
      ht x t v * (ht x s u * (bit x j * rk s t j 3 x)) := by
    rcases hit_cases x s u with p|p <;> rcases hit_cases x t v with q|q <;>
      rcases flag_alt x j with k|k <;> by_cases z : back s t j x=3 <;>
      simp [chosen,Spread,p,q,k,z,rk,Kestrel.mark]
  change sum3 (fun v => _) = ht x s u*_
  simp only [f,Kestrel.sum_right,hit_sum]
  simp only [Nat.mul_left_comm,Nat.mul_comm]

/-- Exactly six full pair boxes in every row, even through the hole. -/
theorem row_six (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (v : Letter) :
    total L (chosen s t j u v)=6 :=
  sum_eq_cap (g:=fun _ => 6) (row_cap h d e) (chosen_total d) v

theorem pair_two (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (v l : Letter) :
    total L (shade a l (chosen s t j u v))=2 :=
  sum_eq_cap (g:=fun _ => 2) (chosen_two h d e v)
    ((collect_colour L a _).trans (row_six h d e v)) l

end Ternary.Tinamou
