import Ternary.MotacillaNormalize

/-! The two centre patterns and three possible line directions in each. -/
namespace Ternary.Motacilla
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}

variable {δ₀ : Bool}
def Pattern (δ₀ : Bool) (i : Pos) (L : List (Box 6)) (s : I) :=
  ∃ D : Field δ₀, D.L=L ∧ D.s=s ∧ Oriented D i

theorem six_cases (h : Double L) (m : L.length=78) (p : 2≤many L s) :
    (Pattern true .T L s ∨ Pattern true .B L s ∨ Pattern true .C L s) ∨
    (Pattern false .T L s ∨ Pattern false .A L s ∨ Pattern false .C L s) := by
  obtain ⟨d,D,k,w⟩ := tables_exist h m p
  obtain ⟨i,n,y⟩ := direction D.cov D.size D.dbl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,q⟩ := D.order
  cases d
  · right
    rcases q i with l|l|l|l|l|l <;> subst i
    · contradiction
    · exact .inl ⟨D,k,w,y⟩
    · exact .inl ⟨D.reverseJ,k,w,y⟩
    · exact .inr (.inl ⟨D,k,w,y⟩)
    · exact .inr (.inl ⟨D.reverseA,k,w,y⟩)
    exact .inr (.inr ⟨D,k,w,y⟩)
  left
  rcases q i with l|l|l|l|l|l <;> subst i
  · contradiction
  · exact .inl ⟨D,k,w,y⟩
  · exact .inl ⟨D.reverseJ,k,w,y⟩
  · exact .inr (.inr ⟨D.reverseC,k,w,y⟩)
  · exact .inr (.inl ⟨D,k,w,y⟩)
  exact .inr (.inr ⟨D,k,w,y⟩)

end Ternary.Motacilla
