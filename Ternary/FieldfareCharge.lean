import Ternary.FieldfareUnit

/-! A constant-one rectangle can be subtracted without losing nonnegativity or splitting. -/
namespace Ternary.Fieldfare
open Lower Chart
set_option maxHeartbeats 3190000
set_option maxRecDepth 4096

open Greylag Rosella Rufous Cisticola Songlark
variable {n : Nat} {p : Crane.Cuts n → Nat} {X Y : Crane.Cuts n} {i : Fin n}
variable {c : Fin n → Fin 3}
def subtract (p : Crane.Cuts n → Nat) (c : Fin n → Fin 3) (X : Crane.Cuts n) :=
  p X-unitBox c X

def Flat (p : Crane.Cuts n → Nat) (c : Fin n → Fin 3) :=
  ∀ X, Valid X → X.length=n → unitBox c X=1 → p X=1

theorem funded {X : Crane.Cuts n} (a : Twite.Regular p) (r : Flat p c)
    (s : Valid X) : unitBox c X≤p X := by
  have w := length_le s
  by_cases z : X.length=n
  · have h := bound c X
    by_cases y : unitBox c X=1
    · rw [r X s z y];exact h
    omega
  obtain ⟨j,e⟩ := can_grow (X:=X) (by omega)
  have t := four_mono (fun v => funded a r (valid_more s e v))
  rw [a.all s e,split_box] at t;omega
termination_by n-X.length
decreasing_by simp only [List.length_cons];omega

theorem charge (a : Twite.Regular p) (r : Flat p c) (s : Valid X) (e : Free X i) :
    Greylag.four (fun u => subtract p c ((i,u)::X))=2*subtract p c X := by
  have t := a.all s e
  have b := split_box c X i
  have h (u : Cut) := funded a r (valid_more s e u)
  have := h none;have := h (some 0);have := h (some 1);have := h (some 2)
  have := funded a r s
  simp only [Greylag.four,subtract] at *
  omega

end Ternary.Fieldfare
