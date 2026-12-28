import Ternary.MegapodeFour

/-! Detect the main positions by actual occurrences. -/
namespace Ternary.Megapode
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- The flags on the complementary pair agree at every occurrence of a frame. -/
theorem linked_flags (f : Frame L s u a b c t j) {x : Box 6}
    (p : x∈L) (q : ht x s u=1) : bit x a=bit x b := by
  have y := accepts f p
  rw [q,Nat.one_mul] at y
  unfold ban at y
  split at y <;> omega

/-- A transverse cut through a centre remembers both J positions. -/
theorem hub_main (h : Double L) (f : Frame L s u a b c t j)
    (g : Frame L c l d e s k₀ v₀) : t=k₀ ∨ t=v₀ := by
  have o : Six s t j c a b := Palmchat.switch f.sep
  obtain ⟨x,p,_,q,xt,xj,_,xa,xb⟩ :=
    strip_exists h (show Slot L true s t j u from ⟨_,_,_,f⟩) o l
  have z := linked_flags g p q
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,all⟩ := f.sep
  have other (i : I) (ic : c≠i) (is : i≠s) (it : t≠i) : bit x i=1 := by
    rcases all i with w|w|w|w|w|w <;> subst i <;> first | assumption | contradiction
  obtain ⟨cd,ce,_,_,_,de,ds,_,_,es,_,_,_,_,_,r⟩ := g.sep
  obtain ⟨_,_,_,st,_,_,_,_,_,_,_,_,ct,_⟩ := f.sep
  rcases r t with w|w|w|w|w|w
  · exact False.elim (ct w.symm)
  · subst t; have := other e ce es de; omega
  · subst t; have := other d cd ds de.symm; omega
  · exact False.elim (st w.symm)
  · exact Or.inl w
  exact Or.inr w

end Ternary.Megapode
