import Ternary.FirecrestConflict

/-! Three distinct marked axes lead to the impossible incidence system. -/
namespace Ternary.Firecrest
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem main_slot (h : Double L) (m : L.length=78)
    (st : s≠t) (sj : s≠j) (tj : t≠j)
    (p : Minimum L s u) (q : Ready L t) (r : Ready L j) :
    Slot L true s t j u := by
  obtain ⟨a,b,c,d,e,f⟩ := frame_of_minimum h p
  rcases triple_J h m f st sj tj q r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨_,_,_,f⟩
  exact ⟨_,_,_,f.ij⟩

theorem no_triple (h : Double L) (m : L.length=78)
    (st : s≠t) (sj : s≠j) (tj : t≠j)
    (p : Ready L s) (q : Ready L t) (r : Ready L j) : False := by
  obtain ⟨u,f⟩ := p
  obtain ⟨v,g⟩ := q
  obtain ⟨w,k⟩ := r
  have a := main_slot h m st sj tj f ⟨v,g⟩ ⟨w,k⟩
  have b := main_slot h m tj st.symm sj.symm g ⟨w,k⟩ ⟨u,f⟩
  have c := main_slot h m sj.symm tj.symm st k ⟨u,f⟩ ⟨v,g⟩
  obtain ⟨i,l,o,d⟩ := a
  let D : Nest := ⟨L,s,t,j,o,i,l,u,v,w,h,Palmchat.switch d.sep,⟨i,l,o,d⟩,b,c⟩
  exact no_nest D m

end Ternary.Firecrest
