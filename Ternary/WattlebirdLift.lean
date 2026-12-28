import Ternary.WattlebirdFront

/-! A minimum plane forces twenty-six triples in the eleven-edge profile. -/
namespace Ternary.Wattlebird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem lifted (f : Frame L s u a b c t j) :
    12≤Xij L t j+Sora.count L s t j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,tj,_⟩ := f.sep
  have q : 12=total L (Lapland.rearCut s t j u 0) := (front_twelve f).symm
  rw [←Kingbird.edge_eq L tj,q]
  simp only [Sora.count,Thornbill.edge,←total_plus]
  apply total_le; intro x mem
  have p := J_shape (show Slot L true s t j u from ⟨a,b,c,f⟩) mem
  have y := f.sep.mass x
  change ht x s u * rk s t j 0 x ≤ bothAt t j 2 x + Sora.cube s t j x
  rcases hit_cases x s u with b₀|b₀
  · simp [b₀]
  by_cases v₀ : back s t j x=0
  · obtain ⟨e,g⟩ := (p b₀).1 v₀
    have : bit x a+bit x b+bit x c=0 := by rwa [J_back f] at v₀
    change _ ≤ _ + if pairs x=3 ∧ bit x s=1 ∧ bit x t=1 ∧ bit x j=1 then 1 else 0
    simp only [b₀,Nat.one_mul,rk,Kestrel.mark,v₀,ite_true,bothAt]
    have := Kestrel.bits x s
    split <;> split <;> omega
  simp [rk,Kestrel.mark,v₀]

theorem at_least_26 (r : Sparse L) (f : Frame L s u a b c t j) :
    26≤C L 3 := by
  obtain ⟨_,_,_,st,sj,_,_,_,_,_,_,_,_,_,tj,_⟩ := f.sep
  have z := r.range t j
  have y := marked_even (by decide) (by decide) r.cov r.point r.lines
    (by have := r.edges; omega) ⟨st,sj,tj⟩ (by omega) (lifted f)
  have := vol6 r.cov; have := r.point; have := r.lines; have := r.edges
  omega

end Ternary.Wattlebird
