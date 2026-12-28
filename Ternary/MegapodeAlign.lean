import Ternary.MegapodeWitness

/-! Full alignment across two mutually central planes. -/
namespace Ternary.Megapode
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem swap_hub (f : Six s a b c t j) : Six c a b s t j := by
  obtain ⟨sa,sb,sc,st,sj,ab,ac,at',aj,bc,bt,bj,ct,cj,tj,r⟩ := f
  refine ⟨ac.symm,bc.symm,sc.symm,ct,cj,ab,sa.symm,at',aj,
    sb.symm,bt,bj,st,sj,tj,?_⟩
  intro i
  rcases r i with y|y|y|y|y|y <;> simp [y]

/-- At a crossing of centre type one may use identical labels for all
four uncut axes. This does not require the ambient size to be 78. -/
theorem hub_aligned (h : Double L) (f : Frame L s u a b c t j)
    (m : Minimum L c l) : Frame L c l a b s t j := by
  obtain ⟨_,_,sc,_,_,_,_,_,_,_,_,_,_,_,tj,_⟩ := f.sep
  cases Violet.reverse h m sc.symm (f.hub h) with
  | @hub d e i k g =>
    have p := hub_main h f g
    have q := hub_main h f.ij g
    have o := swap_hub f.sep
    rcases p with p|p <;> rcases q with q|q
    · exact False.elim (tj (p.trans q.symm))
    · rw [p,q] at o ⊢
      exact reframeJ o g
    · rw [p,q] at o ⊢
      exact reframeJ o g.ij
    exact False.elim (tj (p.trans q.symm))

end Ternary.Megapode
