import Ternary.PalmchatCommon

/-! A changed role forces the entire exchange. -/
namespace Ternary.Palmchat
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}
theorem flipLeft (f : Six s a b c t j) : Six s c j t a b := by
  obtain ⟨xsa,xsb,xsc,xst,xsj,xab,xac,xat,xaj,xbc,xbt,xbj,xct,xcj,xtj,k⟩ := f
  refine ⟨xsc,xsj,xst,xsa,xsb,xcj,xct,xac.symm,xbc.symm,xtj.symm,xaj.symm,xbj.symm,xat.symm,xbt.symm,xab,?_⟩
  intro i; rcases k i with l|l|l|l|l|l <;> simp [l]

theorem flipRight (f : Six s a b c t j) : Six s c t j a b := by
  obtain ⟨xsa,xsb,xsc,xst,xsj,xab,xac,xat,xaj,xbc,xbt,xbj,xct,xcj,xtj,k⟩ := f
  refine ⟨xsc,xst,xsj,xsa,xsb,xct,xcj,xac.symm,xbc.symm,xtj,xat.symm,xbt.symm,xaj.symm,xbj.symm,xab,?_⟩
  intro i; rcases k i with l|l|l|l|l|l <;> simp [l]

theorem reframeJ (f : Six s a b c t j) (g : Frame L s v d e c t j) :
    Frame L s v a b c t j := by
  rcases rem_two (switch f) (switch g.sep) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact g
  exact g.ab

/-- The roles must change on all four noncentral axes or on none. -/
theorem exchange_all (h : Double L) (m : L.length=78) (p : 2≤many L s)
    (f : Frame L s u a b c t j) (g : Frame L s v d e i a b) (n : u≠v) :
    Frame L s v t j c a b := by
  obtain ⟨_,_,si,_,_,_,ai,_,_,bi,_⟩ := switch g.sep
  rcases rem_three f.sep si ai bi with w₀|w₀|w₀ <;> subst i
  · exact reframeJ (switch f.sep) g
  · have w : Six s c j t a b := flipLeft f.sep
    exact False.elim (move_pair h m p f (reframeJ w g) n)
  have w : Six s c t j a b := flipRight f.sep
  exact False.elim (move_pair h m p f.ij (reframeJ w g) n)

end Ternary.Palmchat
