import Ternary.SolitaireSide

/-! Any three marks occupy exactly the front triple. -/
namespace Ternary.Solitaire
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- If there are two other marked axes, both must be J positions.
The ambient cover is not assumed to have an a priori alignment. -/
theorem triple_J (h : Double L) (m : L.length=78) (f : Frame L s u a b c t j)
    (sd : s≠d) (se : s≠e) (de : d≠e) (p : Ready L d) (q : Ready L e) :
    (d=t ∧ e=j) ∨ (d=j ∧ e=t) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,all⟩ := f.sep
  have single (i k : I) (si : s≠i) (sk : s≠k) (ik : i≠k)
      (y : Ready L i) (z : Ready L k) : i=t ∨ i=j := by
    rcases all i with x|x|x|x|x|x
    · exact False.elim (si x.symm)
    · subst i
      obtain ⟨n,r,o⟩ := f.hinge h y
      have b₁ : ¬Ready L b := no_both h m f y
      rcases all k with x|x|x|x|x|x <;> grind -lia
    · subst i
      obtain ⟨n,r,o⟩ := f.ab.hinge h y
      have a₁ : ¬Ready L a := no_both h m f.ab y
      rcases all k with x|x|x|x|x|x <;> grind -lia
    · subst i
      have a₁ : ¬Ready L a := fun x => (f.hinge h x).1 y
      have b₁ : ¬Ready L b := fun x => (f.ab.hinge h x).1 y
      have t₁ : ¬Ready L t := fun x => f.wing h x y
      have j₁ : ¬Ready L j := fun x => f.ij.wing h x y
      rcases all k with x|x|x|x|x|x <;> grind -lia
    · exact .inl x
    exact .inr x
  have x := single d e sd se de p q
  have y := single e d se sd de.symm q p
  grind -lia

end Ternary.Solitaire
