import Ternary.FoldBitsPair

namespace Ternary.Span
open Chart Lower
variable {α : Type} {D : List α} {p : α → Fin 5 → Fin 3}

variable {l q y : Fin 5 → Nat}

def Profiles (a b c : Nat) :=
  (a=2 ∧ b=0 ∧ c=4) ∨ (a=0 ∧ b=0 ∧ c=6) ∨ (a=1 ∧ b=2 ∧ c=3) ∨
  (a=0 ∧ b=2 ∧ c=4) ∨ (a=0 ∧ b=4 ∧ c=2)

theorem Odd.classify (h : Odd D p) (sz : D.length=6) :
    Profiles (cnt D p 4) (cnt D p 6) (cnt D p 8) := by
  have b := h.bounds sz
  have e := h.singles sz
  by_cases l : cnt D p 6=0
  · have u := (h.sizes sz).1.trans l
    have no (i) : L D p i = 0 := by have := sumI_ge (L D p) i;omega
    have k := evenSum (fun i => (h.poly sz).privateEven i (no i) (no _))
    rw [(h.sizes sz).2.1] at k
    unfold Profiles;omega
  unfold Profiles;omega

end Ternary.Span
