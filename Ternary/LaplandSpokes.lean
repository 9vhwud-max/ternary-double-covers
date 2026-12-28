import Ternary.LaplandRods

/-! Restriction on the incident edges and on the possible line directions. -/
namespace Ternary.Lapland
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem spoke_box (f : Frame L s u a b c t j) (g : Frame L t v d e i s j)
    {x : Box 6} (mem : x∈L) :
    Chough.bar s 2 x ≤ bothAt s c 2 x + bothAt s j 2 x + spare s t j u v x := by
  have p := Palmchat.accepts f mem
  have q := Palmchat.accepts g mem
  by_cases z : pairs x=2 ∧ bit x s=1
  · by_cases y : bit x j=1 ∨ bit x c=1
    · unfold Chough.bar bothAt
      split <;> split <;> split <;> omega
    have p₀ : ht x s u=0 := by
      have := f.sep.mass x
      have := hit_cases x s u
      unfold ban at p
      split at p <;> omega
    have q₀ : ht x t v=0 := by
      have := g.sep.mass x
      have := hit_cases x t v
      unfold ban at q
      split at q <;> omega
    have l : bit x j=0 := by have := Kestrel.bits x j; omega
    simp [Chough.bar,spare,z,l,p₀,q₀]
  simp [Chough.bar,z]

theorem spokes (h : Double L) (m : L.length=78) (f : Frame L s u a b c t j)
    (g : Frame L t v d e i s j) :
    nPair L s 2 ≤ Xij L s c+Xij L s j+2 := by
  obtain ⟨_,_,sc,_,sj,_⟩ := f.sep
  rw [←edge_eq L sc,←edge_eq L sj]
  refine Nat.le_trans ?_ (Nat.add_le_add_left (spare_two h m f g) _)
  simp only [nPair,Thornbill.edge,←total_plus]
  apply total_le; intro x r
  exact spoke_box f g r

theorem axes (h : Double L) (m : L.length=78) (f : Frame L s u a b c t j)
    (g : Frame L t v d e i s j) :
    C L 0+C L 1 ≤ 2+nPair L j 1+nPair L c 1+nPair L i 1 := by
  have := lift_centre f
  have := lift_centre g
  have := rods h m f g
  omega

theorem three_lines (h : Double L) (m : L.length=78) (f : Frame L s u a b c t j)
    (g : Frame L t v d e i s j) (p : C L 0=0) (q : C L 1=3) :
    nPair L j 1=3 ∨ nPair L c 1=3 ∨ nPair L i 1=3 := by
  have := axes h m f g
  have := line_switch h p q j
  have := line_switch h p q c
  have := line_switch h p q i
  omega

end Ternary.Lapland
