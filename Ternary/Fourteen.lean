import Ternary.AxisFour
import Ternary.Letters
import Ternary.Normal
import Ternary.Colour

/-! # Fourteen equivalence classes of optimal double covers

The domain of the final bijection is a quotient of *all* 21-box covers.
There is no hypothesis about their supports, labels, or expression as
a standard family. Equivalence permits permuting all four coordinates,
independent alphabet permutations and reordering the list of boxes. -/
namespace Ternary.Label

def model (i : Fin 14) := standard (rep i)

theorem model_valid (i : Fin 14) : Double (model i) ∧ (model i).length = 21 :=
  ⟨standard_double _, family_length _ _ _⟩

theorem model_separate {i j : Fin 14} (h : Iso (model i) (model j)) : i=j :=
  separate ((standard_iff _ _).mp h)

theorem model_exists {L : List (Box 4)} (h : Double L) (hl : L.length = 21) :
    ∃ i, Iso L (model i) := by
  obtain ⟨U,V,W,hu,hv,hw,hd,hi⟩ := split_optimal h hl
  obtain ⟨f,g,hf,hg,c,hc⟩ := recover U V W hu hv hw hd
  obtain ⟨i,hr⟩ := exhaustive c
  have h₁ := hi.trans (Iso.of_perm hc)
  have h₂ := h₁.trans (standard_iso f g hf hg c).symm
  exact ⟨i,h₂.trans ((standard_iff _ _).mpr hr)⟩

def Optimum := {L : List (Box 4) // Double L ∧ L.length=21}

def sameClass : Setoid Optimum where
  r a b := Iso a.val b.val
  iseqv := ⟨fun a => Iso.refl a.val,fun h => Iso.symm h,fun h k => Iso.trans h k⟩

abbrev Classes := Quotient sameClass

def represent (i : Fin 14) : Classes := Quotient.mk sameClass ⟨model i,model_valid i⟩

theorem represent_inj (i j : Fin 14) (e : represent i = represent j) : i=j :=
  model_separate (Quotient.exact e)

theorem represent_onto (Q : Classes) : ∃ i, represent i = Q := by
  refine Quotient.inductionOn Q ?_
  intro a
  obtain ⟨i,hi⟩ := model_exists a.property.1 a.property.2
  exact ⟨i,Quotient.sound hi.symm⟩

end Ternary.Label

namespace Ternary
open Label

/-- An explicit bijection from Fin 14 to the quotient of all optimizers. -/
theorem fourteen_classes :
    (∀ i j : Fin 14, represent i = represent j → i = j) ∧
    (∀ Q : Classes, ∃ i : Fin 14, represent i = Q) :=
  ⟨represent_inj, represent_onto⟩

end Ternary
