import Ternary.TinamouRows

/-! Row size from an exact count of rear types. -/
namespace Ternary.Tinamou
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- Number of parent occurrences reaching both specified letters. -/
def rowSize (L : List (Box 6)) (s t : I) (u v : Letter) :=
  total L (fun x => ht x s u * ht x t v)

def ticket (s t j : I) (x : Box 6) :=
  rk s t j 0 x + 2*rk s t j 1 x + 2*rk s t j 2 x + 2*rk s t j 3 x

theorem single_fee (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (v w : Letter) :
    cell L s t j u v w (ticket s t j)=18+4*weak L s t j u v w := by
  unfold ticket
  simp only [cell_add,cell_scale]
  obtain ⟨p,q,r⟩ := alternative h d v w
  have z := high_count h d e v w
  unfold Kestrel.count at *
  omega

theorem row_bill (d : Slot L true s t j u) (e : Six s t j a b c) (v : Letter) :
    sum3 (fun w => cell L s t j u v w (ticket s t j)) =
      2*rowSize L s t u v+2*total L (chosen s t j u v) := by
  unfold rowSize Kestrel.cell
  rw [Sora.sum3tot,← total_scale,← total_scale,← total_plus]
  apply Sora.same; intro x p
  simp only [Kestrel.sum_mul,Kestrel.sum_right,hit_sum]
  rcases hit_cases x s u with i|i
  · simp [chosen,Spread,i]
  rcases hit_cases x t v with k|k
  · simp [chosen,Spread,k]
  have := back_cap e x
  rcases (show back s t j x=0 ∨ back s t j x=1 ∨ back s t j x=2 ∨
      back s t j x=3 by omega) with f|f|f|f
  · simp [i,k,ticket,rk,Kestrel.mark,chosen,Spread,((J_shape d p i).1 f).2,f]
  · simp [i,k,ticket,rk,Kestrel.mark,chosen,Spread,((J_shape d p i).2 (.inl f)).2,f]
  · simp [i,k,ticket,rk,Kestrel.mark,chosen,Spread,((J_shape d p i).2 (.inr f)).2,f]
  rcases flag_alt x j with b|b <;> simp [i,k,ticket,rk,Kestrel.mark,chosen,Spread,b,f]

theorem row_size (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (v : Letter) :
    rowSize L s t u v=21+2*sum3 (weak L s t j u v) := by
  have p := row_bill d e v
  rw [row_six h d e v] at p
  simp only [single_fee h d e v,sum3] at p
  unfold sum3; omega

end Ternary.Tinamou
