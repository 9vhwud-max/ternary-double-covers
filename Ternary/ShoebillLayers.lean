import Ternary.ShoebillReading

/-! Sum the private prices over every choice of the starred subset. -/
namespace Ternary.Shoebill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}
open Bustard
variable {G : List (List (Box (d+1)))} {u v : Fin d}
open Bowerbird
variable {α : Type} {S : List α} {f : α → Signal d} {g : α → Signal (d+1)}

variable {k : Nat} {H : List (List (Box (d+k)))} {u : α → Signal (d+k)}

theorem restrict (h : Good S u) (e : Covered S u []) :
    Good S (fun a => rest d k (u a)) ∧ Covered S (fun a => rest d k (u a)) [] := by
  induction k with
  | zero => exact ⟨h,e⟩
  | succ k ih => exact ih (branch_good h none) (branch_cover e none)

theorem every (h : Regular H) (R : Order (d+k)) :
    minimum d≤total H (fun C => (card C).sample (d:=d) (k:=k) R) := by
  have y := ordered h R
  obtain ⟨p,q⟩ := actual y.physical y.solid y.panel
  obtain ⟨a,b⟩ := restrict (d:=d) (k:=k) (start_good p) q
  have t := general a b
  rw [List.length_nil,Nat.add_zero,Railbird.base] at t
  refine Nat.le_trans t (Nat.le_of_eq ?_)
  simp only [orderGroups,total,List.map_map,Function.comp_def]
  exact congrArg List.sum (List.map_congr_left (fun C m =>
    (read_sample (h.panel _ m) (twice h m) R).symm))

/-- Every multiple-star layer supplies a separate binomial inequality. -/
theorem layers (h : Regular H) :
    bin (d+k) k*minimum d≤
      total H (fun C => mixCount k (fee C) (sumI (pin C)) (Fulvetta.moving C)) := by
  have q := average (d:=d) (k:=k) (v:=card) (every h)
  exact Nat.le_trans q (Nat.le_of_eq
    (congrArg List.sum (List.map_congr_left (fun _ m => card_measure (h.panel _ m) k))))

end Ternary.Shoebill
