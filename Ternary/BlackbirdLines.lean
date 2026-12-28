import Ternary.BlackbirdOrder

/-! Exact point and line sums in three front and three rear coordinates. -/
namespace Ternary.Blackbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z : Letter}


/-- Written with six named axes, with no coordinate order assumption. -/
theorem point_exact (h : Double L) (e : Six s t j a b c) (u v w l r z : Letter) :
    cell L s t j u v w (fun x => ht x a l * (ht x b r * ht x c z))=2 := by
  let p := Cedar.word (naming s t j a b u v w l r z)
  have d (A : List (Box 6)) : total A (fun x => hit x p) = tally A p := rfl
  rw [← show tally L p=2 from h p,← d]
  unfold Kestrel.cell
  exact congrArg (total L) (funext fun x => ordered_hit e x u v w l r z)

theorem line_exact (h : Double L) (e : Six s t j a b c) (u v w l r : Letter) :
    cell L s t j u v w
      (fun x => ht x a l * (ht x b r * (1+bit x c)))=6 := by
  have k : sum3 (fun z =>
      cell L s t j u v w (fun x => ht x a l * (ht x b r * ht x c z)))=6 := by
    simp only [point_exact h e _ _ _ _ _ _,sum3]
  unfold Kestrel.cell at k ⊢
  simp only [Sora.sum3tot,Kestrel.sum_mul,hit_sum] at k
  exact k

theorem across_six (e : Six s t j a b c) : Six s t j a c b := by
  obtain ⟨st,sj,sa,sb,sc,tj,ta,tb,tc,ja,jb,jc,ab,ac,bc,all⟩ := e
  refine ⟨st,sj,sa,sc,sb,tj,ta,tc,tb,ja,jc,jb,ac,ab,bc.symm,?_⟩
  intro i
  rcases all i with k|k|k|k|k|k <;> simp [k]

end Ternary.Blackbird
