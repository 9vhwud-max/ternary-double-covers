import Ternary.Classification
import Ternary.Permute
import Ternary.Sweep
import Ternary.Support

/-! Exclusion of all alternative four-dimensional profiles of size 21.
No external enumeration or data input is required. -/
namespace Ternary
namespace Support

private theorem relaxed {x : P3} (h : ok3 x) : row x :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, rigid x h⟩

private theorem reduced {a b : P3} (h : projection4 a b) : admissible a b := by
  obtain ⟨x,y,z,hx,hy,hz,hf⟩ := h
  exact ⟨x,y,z,relaxed hx,relaxed hy,relaxed hz,hf⟩

private theorem finish {a b c d e : Nat}
    (vol : a + 2*b + 4*c + 8*d + 16*e = 162)
    (len : a+b+c+d+e = 21)
    (h₂ : 162 ≤ 9*a + 12*b + 13*c + 9*d)
    (h₂' : 162 ≤ 9*a + 12*b + 12*c + 10*d)
    (h₃ : 12 ≤ 2*a + 2*b + c)
    (hb : 9 ≤ b) :
    a = 0 ∧ b = 9 ∧ c = 0 ∧ d = 6 ∧ e = 6 := by
  omega

theorem optimal (x : P4) (h : ok4 x) :
    c40 x = 0 ∧ c41 x = 9 ∧ c42 x = 0 ∧ c43 x = 6 ∧ c44 x = 6 := by
  obtain ⟨vol,len,s,t,u,v,h0,h1,h2,h3⟩ := h
  apply finish vol len s t u
  apply Nat.le_of_not_lt
  intro hb
  have h : loose x := ⟨vol,len,s,t,u,v,hb,reduced h0,reduced h1,reduced h2,reduced h3⟩
  obtain ⟨a,b,z,hp,hz,hw,hf⟩ := canonical h
  exact exclude_canonical hp hz hw hf

end Support

theorem optimal_shape : OptimalShape := Support.to_shape Support.optimal

theorem four_cut : FourCut := shape_to_cut optimal_shape

end Ternary
