import Ternary.CockatielParity

/-! Nine rear hits at a blank third axis, with the equality case. -/
namespace Ternary.Cockatiel
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem rear_nine (h : Double L) (A : C L 0=0) (z : Six s t j a b c)
    (x : Xi L s=0)
    (w : ∀ v, Y L s t v%2=0) (y : ∀ v, Y L s j v%2=0) :
    9≤Xi L a+Xi L b+Xi L c+2*span L s a b c ∧
    (Xi L a+Xi L b+Xi L c+2*span L s a b c=9 → span L s a b c≤2 →
      (Xi L a=0 → Xij L s a=0) ∧ (Xi L b=0 → Xij L s b=0) ∧
      (Xi L c=0 → Xij L s c=0)) := by
  obtain ⟨_,_,sa,sb,sc,_⟩ := id z
  have r (v : Letter) : 3≤Y L s a v+Y L s b v+Y L s c v ∧
      (Y L s a v+Y L s b v+Y L s c v=3 →
        (Y L s a v=0 ∨ Y L s a v=3) ∧ (Y L s b v=0 ∨ Y L s b v=3) ∧
        (Y L s c v=0 ∨ Y L s c v=3)) := by
    have o := odd_row h A s x v
    rw [z.sum,Myrtle.y_self] at o
    have := w v; have := y v
    have := Y_ne_one h A s x a v; have := Y_ne_one h A s x b v
    have := Y_ne_one h A s x c v
    omega
  have p := Y_sum L s a sa; have q := Y_sum L s b sb; have l := Y_sum L s c sc
  have k₀ := r 0; have k₁ := r 1; have k₂ := r 2
  unfold sum3 at p q l
  unfold span
  refine ⟨by omega,?_⟩
  intro e n
  have v₀ := k₀.2 (by omega)
  have v₁ := k₁.2 (by omega)
  have v₂ := k₂.2 (by omega)
  refine ⟨?_,?_,?_⟩
  · have := Y_cap L s a sa 0; have := Y_cap L s a sa 1; have := Y_cap L s a sa 2; omega
  · have := Y_cap L s b sb 0; have := Y_cap L s b sb 1; have := Y_cap L s b sb 2; omega
  have := Y_cap L s c sc 0; have := Y_cap L s c sc 1; have := Y_cap L s c sc 2; omega

theorem cycle (z : Six s t j a b c) : Six t j s a b c := by
  obtain ⟨st,sj,sa,sb,sc,tj,ta,tb,tc,ja,jb,jc,ab,ac,bc,all⟩ := z
  exact ⟨tj,st.symm,ta,tb,tc,sj.symm,ja,jb,jc,sa,sb,sc,ab,ac,bc,fun i => by
    have := all i; grind -lia⟩

theorem median (h : Double L) (A : C L 0=0) (f : Frame L s u a b c t j)
    (g : Frame L t v d e i s j) (x : Xi L j=0) :
    9≤Xi L a+Xi L b+Xi L c+2*span L j a b c ∧
    (Xi L a+Xi L b+Xi L c+2*span L j a b c=9 → span L j a b c≤2 →
      (Xi L a=0 → Xij L j a=0) ∧ (Xi L b=0 → Xij L j b=0) ∧
      (Xi L c=0 → Xij L j c=0)) := by
  obtain ⟨_,_,_,_,sj,_,_,_,_,_,_,_,_,cj,_⟩ := f.sep
  obtain ⟨_,_,_,_,tj,_,_,_,_,_,_,_,_,ij,_⟩ := g.sep
  exact rear_nine h A (cycle (cycle (reorder f.sep))) x
    (off_centre h A f sj cj x) (off_centre h A g tj ij x)

end Ternary.Cockatiel
