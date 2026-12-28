import Ternary.PuffbirdLine

/-! The two spare-column rates work even through the hole. -/
namespace Ternary.Puffbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}

theorem bill_line_eq (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) {v : Letter} {F : Nat → Nat} (z : 2*(F 0/2)=F 0)
    {n : Nat} (c₀ : ∀ w, cell L s t j u v w (unit s t j (half F))=n) :
    cutFee L s u (fun x => ht x t v*F (back s t j x))+F 3*6=n+n+n := by
  have k := line_bill d e v z
  rw [row_six h d e v] at k
  rw [← k]
  simp only [sum3,c₀]

theorem two_rates (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (v w : Letter) :
    cell L s t j u v w (unit s t j (half spareS))=3024 ∧
    cell L s t j u v w (unit s t j (half spareT))=5184 := by
  obtain ⟨i,k,q⟩ := alternative h d v w
  have g := high_count h d e v w
  rw [cell_total L e,cell_total L e]
  simp [half,spareS,spareT]
  omega

theorem clear_rates (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (n : weak L s t j u v w≠1) :
    cell L s t j u v w (unit s t j (half meetAll))=2160 ∧
    cell L s t j u v w (unit s t j meetOne)=4320 := by
  have i := (alternative h d v w).1
  have g := high_count h d e v w
  rw [cell_total L e,cell_total L e]
  simp [half,meetAll,meetOne]
  omega

end Ternary.Puffbird
