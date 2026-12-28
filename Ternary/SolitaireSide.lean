import Ternary.SolitaireGap

/-! Recover the two reverse A frames. -/
namespace Ternary.Solitaire
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem align_side (h : Double L) (f : Frame L s u a b c t j)
    (m : Minimum L a v) : Frame L a v s b c t j := by
  obtain ⟨sa,_,_,st,sj,_,_,at',aj,_,bt,bj,ct,cj,tj,_⟩ := f.sep
  cases Violet.reverse h m sa.symm (f.side h) with
  | @side _ _ i k g =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,all⟩ := g.sep
    have p : t=i ∨ t=k := by
      rcases all t with e|e|e|e|e|e <;> grind -lia
    have q : j=i ∨ j=k := by
      rcases all j with e|e|e|e|e|e <;> grind -lia
    rcases p with p|p <;> rcases q with q|q
    · exact False.elim (tj (p.trans q.symm))
    · rw [p,q]; exact g
    · rw [p,q]; exact g.ij
    exact False.elim (tj (p.trans q.symm))

theorem no_both (h : Double L) (m : L.length=78) (f : Frame L s u a b c t j)
    (p : Ready L a) (r : Ready L b) : False := by
  obtain ⟨v,n⟩ := p
  obtain ⟨w,y⟩ := r
  exact no_aa h m f (align_side h f n) (align_side h f.ab y)

end Ternary.Solitaire
