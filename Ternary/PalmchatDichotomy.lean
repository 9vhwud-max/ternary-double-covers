import Ternary.PalmchatExchange

/-! The two remaining relations between parallel minima. -/
namespace Ternary.Palmchat
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}
/-- Either the J positions can be aligned, or the support tables
interchange A and J while preserving their centre. -/
theorem dichotomy (h : Double L) (m : L.length=78) (p : 2≤many L s)
    (l : Twin L s α) (o : u≠α) (n : v≠α) (z : u≠v) :
    (∃ a b, Slot L true s a b u ∧ Slot L true s a b v) ∨
    (∃ a b c t j, Frame L s u a b c t j ∧ Frame L s v t j c a b) := by
  obtain ⟨a,b,x,y⟩ := shared h m p l o n
  rcases x with x|x <;> rcases y with y|y
  · exact .inl ⟨a,b,x,y⟩
  · obtain ⟨d,e,i,g⟩ := x
    obtain ⟨c,t,j,f⟩ := y
    exact .inr ⟨t,j,c,a,b,exchange_all h m p f g z.symm,f⟩
  · obtain ⟨c,t,j,f⟩ := x
    obtain ⟨d,e,i,g⟩ := y
    exact .inr ⟨a,b,c,t,j,f,exchange_all h m p f g z⟩
  obtain ⟨c,t,j,f⟩ := x
  obtain ⟨d,e,i,g⟩ := y
  exact .inl ⟨t,j,⟨a,b,c,f⟩,⟨a,b,c,alignA h m p f g z⟩⟩

end Ternary.Palmchat
