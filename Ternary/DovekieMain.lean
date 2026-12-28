import Ternary.DovekieCeiling

/-! A whole unrestricted coordinate in addition to the nested list. -/
namespace Ternary.Dovekie
open Lower Chart
set_option maxHeartbeats 2620000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Bulbul DawnMix
open scoped Classical
variable {d : Nat} {A M : List (Box (d+1))} {B P : List (Box (d+2))}
variable {T : Cut → Prop} {y : Cut} {w : Window d}
theorem bonds (e : Even A) (o : Ordered A) (h : Covers A M T) : Bonds A M T := by
  induction d generalizing T with
  | zero => exact start e h
  | succ d ih =>
    have L : Letters A M T :=
      fun v => ih (take_even e _) (take_order o _) (take_cover h v)
    have S : Residual A M :=
      ih (take_even e _) (take_order o _) (new_exceptions e o h)
    exact ⟨full_step L S, one_step L S, two_step L S, wide_step L S e o h⟩

theorem unrestricted (h : Mixed A M) (o : Ordered A) :
    2^(d+1)+live A≤A.length+M.length := by
  have p : Covers A M (fun _ => False) := fun y w _ => .inr (mixed_charge h _)
  exact (bonds (even (mixed_even h)) o p).full (by simp [num, Greylag.four])

theorem exact_double (h : Double A) (o : Ordered A) : 2^(d+1) < A.length := by
  have t : Mixed A [] := fun x => by rw [h x]; rfl
  have q := unrestricted t o
  have z : 0<2^(d+1) := Nat.pow_pos (by decide)
  simp only [List.length_nil,live] at q
  split at q <;> omega

end Ternary.Dovekie
