import Ternary.LaplandFront

/-! At most two singleton sides on the remaining front axis outside both planes. -/
namespace Ternary.Lapland
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem strip_bill (f : Frame L s u a b c t j) (v : Letter) :
    cutFee L s u (fun x => 1-bit x j) + cutFee L t v (fun x => 1-bit x j) +
    total L (jointFront s t j u v) + total L (Tinamou.chosen s t j u v) +
    total L (spare s t j u v) + total L (fun x => bit x j) ≤
    L.length + rowSize L s t u v := by
  have d : Slot L true s t j u := ⟨a,b,c,f⟩
  rw [show L.length=total L (fun _ => 1) from by simp [total_const]]
  simp only [cutFee,rowSize,←total_plus]
  apply total_le; intro x mem
  have hs (w : Letter) (r : I) : (axis x r).hit w=ht x r w := rfl
  simp only [hs]
  rcases hit_cases x s u with p|p
  · rcases hit_cases x t v with q|q <;> rcases flag_alt x j with r|r <;>
      simp [spare,jointFront,Tinamou.chosen,Spread,p,q,r]
  rcases hit_cases x t v with q|q
  · rcases flag_alt x j with r|r <;> simp [spare,jointFront,Tinamou.chosen,Spread,p,q,r]
  by_cases b : back s t j x=0
  · simp [spare,jointFront,rk,Kestrel.mark,Tinamou.chosen,Spread,p,q,b,((J_shape d mem p).1 b).2]
  rcases flag_alt x j with r|r <;>
    simp [spare,jointFront,rk,Kestrel.mark,Tinamou.chosen,Spread,p,q,r,b] <;> (try split) <;> omega

theorem spare_two (h : Double L) (m : L.length=78) (f : Frame L s u a b c t j)
    (g : Frame L t v d e i s j) : total L (spare s t j u v)≤2 := by
  have z := Palmchat.switch (Motacilla.rear_cycle f.sep)
  have ⟨st,sj,_,_,_,tj,_⟩ := z
  have p : ¬Ready L j := no_triple h m st sj tj ⟨u,f.minimum⟩ ⟨v,g.minimum⟩
  have r := quiet_depth h p
  rw [depth_eq,total_plus,total_const] at r
  have v₀ := strip_bill f v
  rw [strip17 f,strip17 g,exactly9 h m f g.minimum,
    row_six h (show Slot L true s t j u from ⟨a,b,c,f⟩) z,
    row21 h m f g.minimum] at v₀
  omega

end Ternary.Lapland
