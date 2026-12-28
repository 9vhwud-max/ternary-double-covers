import Ternary.KokakoSurplus

/-! Recover all six mask ranks, not only the price of equality. -/
namespace Ternary.Kokako
open Lower Chart
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 5)}

theorem histogram (h : Mixed A U) (n : A.length+U.length≤32) :
    C U 0=1 ∧ C U 1=5 ∧ C U 2=10 ∧ C U 3=10 ∧ C U 4=5 ∧ C U 5=1 := by
  obtain ⟨v,m,g⟩ := tight h n
  have ab := List.length_eq_zero_iff.mp v
  subst A
  have t := first h
  have k := third h
  have j := slope4 h
  have i := triangle h
  have z := mass5 h
  have y := size5 U
  have r (b : Nat) : C ([] : List (Box 5)) b=0 := rfl
  simp only [r] at t k j i z
  omega

end Ternary.Kokako
