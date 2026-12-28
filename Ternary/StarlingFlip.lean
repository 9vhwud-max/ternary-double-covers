import Ternary.ChiffchaffVisible

/-! The role of the two transverse coordinates may be exchanged. -/
namespace Ternary.Starling
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem flip (e : Six s t j a b c) : Six s j t a b c := by
  obtain ⟨st,sj,sa,sb,sc,tj,ta,tb,tc,ja,jb,jc,ab,ac,bc,all⟩ := e
  refine ⟨sj,st,sa,sb,sc,tj.symm,ja,jb,jc,ta,tb,tc,ab,ac,bc,?_⟩
  intro i; rcases all i with g|g|g|g|g|g <;> simp [g]

theorem flip_back (s t j : I) : back s t j=back s j t := by
  have y : front s t j=front s j t := by funext x; unfold front; omega
  unfold back; rw [y]

theorem five_axes (d : Band L s t j α) (e : Six s t j a b c)
    {x : Box 6} (p : x∈L) (q : pairs x=5) :
    back s t j x=3 ∧ bit x s+bit x t+bit x j=2 := by
  obtain ⟨i,k,n⟩ := mated d e p q
  rw [back_eq e,i,k,n]; rw [e.mass] at q; omega

theorem once_any (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) {x y : Box 6} (p : x∈L) (sx : ht x s u=1)
    (bx : back s t j x=3) (jk : bit x j=1 ∨ bit x t=1)
    (g : y∈L) (sy : ht y s u=1) (by' : back s t j y=0) :
    ht y a (notch x a)+ht y b (notch x b)+ht y c (notch x c)=1 := by
  rcases jk with k|k
  · obtain ⟨v,vx⟩ := touches x t
    exact once h d e p (v:=v) ⟨sx,vx,k,bx⟩ g sy by'
  obtain ⟨v,vx⟩ := touches x j
  rw [flip_back s t j] at bx by'
  exact once h d.swap (flip e) p (v:=v) ⟨sx,vx,k,bx⟩ g sy by'

end Ternary.Starling
