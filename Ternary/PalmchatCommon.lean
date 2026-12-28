import Ternary.PalmchatSlots

/-! A common A pair pins the remaining labels. -/
namespace Ternary.Palmchat
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}
/-- The three axes remaining after the cut and one unordered pair. -/
theorem rem_three (f : Six s a b c t j) (q : s≠i) (p : a≠i) (r : b≠i) :
    i=c ∨ i=t ∨ i=j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,g⟩ := f
  rcases g i with y|y|y|y|y|y <;> grind

theorem rem_two (f : Six s a b c t j) (g : Six s a b c d e) :
    (d=t ∧ e=j) ∨ (d=j ∧ e=t) := by
  obtain ⟨_,_,_,sd,se,_,_,ad,ae,_,bd,be,cd,ce,de,_⟩ := g
  have := rem_three f sd ad bd
  have := rem_three f se ae be
  grind

theorem reframe (f : Six s a b c t j) (g : Frame L s v a b c d e) :
    Frame L s v a b c t j := by
  rcases rem_two f g.sep with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact g
  exact g.ij

theorem turnLeft (f : Six s a b c t j) : Six s a b t j c := by
  obtain ⟨xsa,xsb,xsc,xst,xsj,xab,xac,xat,xaj,xbc,xbt,xbj,xct,xcj,xtj,k⟩ := f
  refine ⟨xsa,xsb,xst,xsj,xsc,xab,xat,xaj,xac,xbt,xbj,xbc,xtj,xct.symm,xcj.symm,?_⟩
  intro i; rcases k i with l|l|l|l|l|l <;> simp [l]

theorem turnRight (f : Six s a b c t j) : Six s a b j t c := by
  obtain ⟨xsa,xsb,xsc,xst,xsj,xab,xac,xat,xaj,xbc,xbt,xbj,xct,xcj,xtj,k⟩ := f
  refine ⟨xsa,xsb,xsj,xst,xsc,xab,xaj,xat,xac,xbj,xbt,xbc,xtj.symm,xcj.symm,xct.symm,?_⟩
  intro i; rcases k i with l|l|l|l|l|l <;> simp [l]

theorem alignA (h : Double L) (m : L.length=78) (p : 2≤many L s)
    (f : Frame L s u a b c t j) (g : Frame L s v a b d e i) (n : u≠v) :
    Frame L s v a b c t j := by
  obtain ⟨_,_,sd,_,_,_,ad,_,_,bd,_⟩ := g.sep
  rcases rem_three f.sep sd ad bd with w₀|w₀|w₀ <;> subst d
  · exact reframe f.sep g
  · have q : Six s a b t j c := turnLeft f.sep
    exact False.elim (move_centre h m p f.ij (reframe q g) n)
  have q : Six s a b j t c := turnRight f.sep
  exact False.elim (move_centre h m p f (reframe q g) n)

end Ternary.Palmchat
