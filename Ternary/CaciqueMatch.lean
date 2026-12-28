import Ternary.CaciqueTip

/-! The diagonal identifies the third omission even across the two directions. -/
namespace Ternary.Cacique
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- Columns in a parallel plane and wings in the crossing
plane see the same third omission. -/
theorem match_tip (h : Double L) (d : Slot L true s t j u)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    {x y : Box 6} (p : x∈L) (n : Tip s t j a b u w l r x)
    (g : y∈L) (q : tone a b l r (wing t j s v) y≠0) :
    notch x c=notch y c := by
  obtain ⟨ay,by',fy,_⟩ := tint q
  have wy : Wing t j s v y := by simpa [wing] using fy
  obtain ⟨i,k,dg⟩ := (diagonal h f (cycleSix (rearSix e)) (notch x c)).2
  obtain ⟨o,po,so,no,co,ao,bo⟩ :=
    to_band h d (rearSix e) (v:=v) (l:=notch x c) (r:=i) (z:=k) dg
  have p₁ := local_test h d (rearSix e) p n.sx n.high (.inr n.bt) po so no co ao bo
  obtain ⟨o',po',to',no',co'⟩ :=
    diagonal_letter h f (cycleSix (rearSix e)) (notch x c)
  obtain ⟨ao',bo'⟩ := dg o' po' to' no' co'
  have p₂ := local_test h f (cycleSix (rearSix e)) g wy.1 wy.2.1 wy.2.2
    po' to' no' co' ao' bo'
  apply Classical.byContradiction; intro z
  simp [Towhee.flag,n.ax,n.bx,ay,by',z] at p₁ p₂
  omega

end Ternary.Cacique
