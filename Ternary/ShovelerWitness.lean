import Ternary.ShovelerTrio

/-! Only simultaneous witnesses can lose a test. -/
namespace Ternary.Shoveler
open Lower Chart
set_option maxHeartbeats 2630000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Bulbul DawnMix
open scoped Classical
variable {d : Nat} {A M : List (Box (d+1))} {B P : List (Box (d+2))}
variable {T : Cut → Prop} {y : Cut} {w : Window d}
open Dovekie
theorem missing (o : Joint B) (g : 0<Fulmar.stars w ∨ ¬common B y) :
    ∃ v, Quiet (turn B) (y,w) v := by
  apply Classical.byContradiction
  intro n
  have r := see_all (y:=y) (w:=w) o (fun v h => n ⟨v,h⟩)
  rcases g with t|t
  · have := r.2;omega
  exact t r.1

theorem restart (e : Even B) (o : Joint B) (h : Covers B P T) :
    Covers (branch none B) (branch none P) (common B) := by
  intro y w g
  have r := (swap_test B P none y w).mpr (h y (none,w) (.inl (Nat.succ_pos _)))
  unfold paidAt at r ⊢
  erw [hits_crop (turn B),hits_crop (turn P)] at r
  by_cases m : 0<hits (crop none (turn B)) (y,w)
  · exact .inl m
  obtain ⟨v,q⟩ := missing o g
  have z := (quiet_parity q (Nat.eq_zero_of_not_pos m)).trans
    (even_crop (swap_even e) (some v) (y,w))
  erw [bit_crop none _ (fun _ => z)] at r
  exact r

end Ternary.Shoveler
