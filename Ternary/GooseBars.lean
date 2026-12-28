import Ternary.GooseForced

/-! At least seven edges on the two spokes and fifteen front triples. -/
namespace Ternary.Goose
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- At a centre-free mark the forced edge prevents any edge to the hub. -/
theorem bars (r : Sparse L) (m : L.length=78) (f : Frame L s u a b c t j)
    (g : Frame L t v d e i s j) :
    3≤Xij L s c ∧ nPair L s 2≤4 ∧ (∀ k, k≠c → Xij L s k=0) := by
  obtain ⟨_,_,sc,_,sj,_,_,_,_,_,_,_,_,cj,_⟩ := f.sep
  have z := forced_front r m f g
  have beam : 3≤Xij L s c := by
    have := (r.hub z).2 c cj
    have := lift_centre f
    omega
  have v₀ : Xij L s j=0 := by
    have a₀ := pair_below L j s
    rw [Xij_symm] at a₀
    have := (r.hub z).1
    rcases r.range s j with p|p|p
    · exact p
    · rcases r.range s c with q|q|q
      · omega
      · have := r.only_three p q; grind -lia
      obtain ⟨y,F,w⟩ := Birch.charge r.cov r.point r.lines
      have yj : y=j := by
        rw [Thornbill.line_eq] at z
        apply Classical.byContradiction; intro n
        have := w.off j (Ne.symm n); omega
      subst y
      obtain ⟨_,_,t₀,_⟩ := (pair_info r w s c).2 q
      have := (pair_info r w s j).1 p
      simp [spill,pick,t₀,cj.symm] at this
    omega
  have h : nPair L s 2≤4 := by
    have := r.degree s
    have := r.range s c
    have := spokes r.cov m f g
    omega
  refine ⟨beam,h,fun k n => ?_⟩
  have := other_pair L s n
  have := r.range s k
  omega

theorem paid (r : Sparse L) (m : L.length=78) (f : Frame L s u a b c t j)
    (g : Frame L t v d e i s j) :
    7≤Xij L s c+Xij L t i ∧ 15≤tri L s t j := by
  have x := bars r m f g
  have y := bars r m g f
  obtain ⟨_,_,_,st,_,_,_,_,_,_,_,_,ct,cj,_⟩ := f.sep
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ij,_⟩ := g.sep
  have w := fronts r.cov m f g
  rw [x.2.2 _ cj.symm,y.2.2 _ ij.symm] at w
  have u : ¬(Xij L s c=3 ∧ Xij L t i=3) := by
    intro p; have := r.only_three p.1 p.2; grind -lia
  omega

end Ternary.Goose
