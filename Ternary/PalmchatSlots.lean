import Ternary.PalmchatMatch

/-! Read the same two axes in the two support tables. -/
namespace Ternary.Palmchat
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}
theorem switch (f : Six s a b c t j) : Six s t j c a b := by
  obtain ⟨sa,sb,sc,st,sj,ab,ac,at',aj,bc,bt,bj,ct,cj,tj,l⟩ := f
  refine ⟨st,sj,sc,sa,sb,tj,ct.symm,at'.symm,bt.symm,
    cj.symm,aj.symm,bj.symm,ac.symm,bc.symm,ab,?_⟩
  intro i; have := l i; grind

theorem read_slot (f : Frame L s u a b c t j) {x : Box 6}
    (p : x∈L) (r : outsideRank s x=2) (z : ht x s u=1) (w : Joined x s d e) :
    Slot L true s d e u ∨ Slot L false s d e u := by
  rcases pair_options f p r z with q|q
  · left
    rcases matching f.sep r q w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨a,b,c,f⟩
    exact ⟨a,b,c,f.ij⟩
  right
  rcases matching (switch f.sep) r q w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨c,t,j,f⟩
  exact ⟨c,t,j,f.ab⟩

theorem shared (h : Double L) (m : L.length=78) (p : 2≤many L s)
    (l : Twin L s α) (o : u≠α) (n : v≠α) :
    ∃ d e, (Slot L true s d e u ∨ Slot L false s d e u) ∧
      (Slot L true s d e v ∨ Slot L false s d e v) := by
  have pos : ∃ x∈L, 0<bridge s α x := by
    apply Classical.byContradiction; intro no
    have q : total L (bridge s α)=total L (fun _ => 0) := by
      apply Sora.same; intro x px
      have : ¬0<bridge s α x := fun y => no ⟨x,px,y⟩
      omega
    rw [total_const] at q
    have := two_bridges h m p l
    omega
  obtain ⟨x,px,b₀⟩ := pos
  obtain ⟨k,b₁,_,e⟩ := bridge_data b₀
  have r : outsideRank s x=2 := by unfold outsideRank; omega
  obtain ⟨a,b,c,t,j,f⟩ := frame_of_minimum h (l u o)
  obtain ⟨_,_,_,_,_,g⟩ := frame_of_minimum h (l v n)
  rcases pair_options f px r (e u o) with w|w
  · exact ⟨t,j,.inl ⟨a,b,c,f⟩,read_slot g px r (e v n) w⟩
  exact ⟨a,b,.inr ⟨c,t,j,f⟩,read_slot g px r (e v n) w⟩

end Ternary.Palmchat
