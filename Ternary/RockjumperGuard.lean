import Ternary.RockjumperField

/-! Only an actual unmarked odd field is charged. -/
namespace Ternary.Rockjumper
open Lower Chart
set_option maxHeartbeats 2640000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Bulbul DawnMix
open scoped Classical
variable {d : Nat} {A M : List (Box (d+1))} {B P : List (Box (d+2))}
variable {T : Cut → Prop} {y : Cut} {w : Window d}
open Dovekie
open Shoveler
variable {r : Nat} {u : Cut} {C Q : List (Box (d+3))}
/-- A mask-free and ordinary-free star, with odd projected pair field. -/
def Trigger (B P : List (Box (d+2))) (y : Cut) (w : Window d) :=
  hits B (y,none,w)=0 ∧ hits P (y,none,w)=0 ∧ field B y w % 2=1

def Guard (B P : List (Box (d+2))) :=
  ∀ y w, Trigger B P y w → common B y ∧ Fulmar.stars w=0

theorem guard_step (o : Guard B P) (h : Covers B P T) :
    Covers (branch none B) (branch none P) (common B) := by
  intro y w g
  have f := h y (none,w) (.inl (Nat.succ_pos _))
  by_cases b : 0<hits B (y,none,w)
  · rw [←(exchange B none y w).2] at b
    erw [hits_crop (turn B)] at b
    exact .inl b
  by_cases p : 0<hits P (y,none,w)
  · rw [←(exchange P none y w).2] at p
    erw [hits_crop (turn P)] at p
    exact .inr (Nat.le_trans p (Nat.le_add_left _ _))
  have t : field B y w%2=0 := by
    by_cases n : field B y w%2=1
    · obtain ⟨r,s⟩ := o y w ⟨by omega,by omega,n⟩
      exact (g.elim (by omega) (fun k => k r)).elim
    omega
  have r := (swap_test B P none y w).mpr f
  unfold paidAt at r
  erw [hits_crop (turn B),hits_crop (turn P),bit_crop none _ (fun _ => t)] at r
  exact r

def Shield : Nat → {d : Nat} → List (Box (d+1)) → List (Box (d+1)) → Prop
  | 0, _, A, _ => Wide A
  | _+1, 0, _, _ => True
  | r+1, _+1, B, P => Guard B P ∧ ∀ u, Shield r (branch u B) (branch u P)

end Ternary.Rockjumper
