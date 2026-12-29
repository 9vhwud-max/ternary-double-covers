import Ternary.PtarmiganRooted

/-! An integral maximum principle with a loss of one on point assignments only. -/
namespace Ternary.Seabird
open Lower Chart
set_option maxHeartbeats 3170000
set_option maxRecDepth 4096

open Greylag Rosella Rufous Cisticola Songlark
variable {n : Nat} {p q : Crane.Cuts n → Nat} {X : Crane.Cuts n}
/-- Domination only on the nonpoint boundary, with no hypothesis on unstarred data. -/
def Boundary (p q : Crane.Cuts n → Nat) :=
  ∀ X, Valid X → X.length=n → Trogon.Starred X → p X≤q X

theorem starred {X : Crane.Cuts n} (a : Twite.Regular p) (b : Twite.Regular q) (h : Boundary p q)
    (s : Valid X) (r : Trogon.Starred X) : p X≤q X := by
  have w := length_le s
  by_cases z : X.length=n
  · exact h X s z r
  obtain ⟨j,e⟩ := can_grow (X:=X) (by omega)
  have u (v : Cut) : p ((j,v)::X)≤q ((j,v)::X) := by
    apply starred a b h (valid_more s e v)
    obtain ⟨i,y⟩ := r
    exact ⟨i,List.mem_cons_of_mem _ y⟩
  have t := four_mono u
  rw [a.all s e,b.all s e] at t
  omega
termination_by n-X.length
decreasing_by simp only [List.length_cons];omega

def Points (p q : Crane.Cuts n → Nat) :=
  ∀ X, Valid X → X.length=n → ¬Trogon.Starred X → p X≤q X+1

theorem compare {X : Crane.Cuts n} (a : Twite.Regular p) (b : Twite.Regular q) (h : Boundary p q)
    (t : Points p q) (s : Valid X) : p X≤q X+1 := by
  by_cases v : Trogon.Starred X
  · have := starred a b h s v;omega
  have w := length_le s
  by_cases z : X.length=n
  · exact t X s z v
  obtain ⟨j,e⟩ := can_grow (X:=X) (by omega)
  have y := starred a b h (valid_more s e none) ⟨j,List.mem_cons_self⟩
  have u (v : Fin 3) := compare a b h t (valid_more s e (some v))
  have := u 0;have := u 1;have := u 2
  have := a.all s e;have := b.all s e
  simp only [Greylag.four] at *
  omega
termination_by n-X.length
decreasing_by simp only [List.length_cons];omega

theorem root (a : Twite.Regular p) (b : Twite.Regular q) (h : Boundary p q)
    (t : Points p q) : p []≤q []+1 := compare a b h t (by simp [Valid])

end Ternary.Seabird
