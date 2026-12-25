import Ternary.MagpieOdd

/-! Use the incidence of a two-edge at the centre only once. -/
namespace Ternary.Martin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis hiding degree
variable {f : Fin d → Fin d}

open Wagtail


open Magpie
def red (p : Nat) := if 3≤p ∧ p%2=1 then 1 else 0

def stamp (L : List (Box d)) (s i : Fin d) :=
  if 0<degree L red i ∨ (i=s ∧ 0<degree L unit s) then 1 else 0

theorem total_degree (L : List (Box d)) (i : Fin d) :
    degree L unit i+degree L two i+degree L heavy i+1 ≤ d := by
  have u (j) : present (Xij L i j)+base i j ≤ 1 := by
    by_cases e : i=j
    · simp [present,Xij,base,e]
    simp [base,Ne.symm e,present]; split <;> decide
  have x := sumI_mono u
  rw [sumI_add,base_sum,p_one,Nat.one_mul] at x
  rwa [←split_present]

theorem red_cap (L : List (Box d)) (i : Fin d) :
    degree L heavy i ≤ degree L Magpie.four i+degree L red i ∧
    degree L red i ≤ degree L heavy i := by
  have h (p : Nat) : heavy p≤Magpie.four p+red p ∧ red p≤heavy p := by
    unfold heavy Magpie.four red; grind
  constructor
  · unfold degree
    rw [←sumI_add]
    exact sumI_mono fun j => (h (Xij L i j)).1
  exact sumI_mono fun j => (h (Xij L i j)).2

theorem treatment (L : List (Box d)) (i : Fin d) :
    degree L two i*degree L heavy i + 2*degree L unit i*degree L Magpie.four i +
      2*degree L Magpie.four i*(degree L heavy i-1) ≤ slice (due L) i := by
  have h := due_all L i
  rw [split_high] at h
  have q := row_balance (Z:=0) (tall L i) h
  simpa only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero] using q

theorem neighbour (H : Hub L s o) (e : i≠s) :
    degree L unit i + two (Xij L s i) ≤ 1 ∧
    two (Xij L s i) ≤ degree L two i := by
  rw [unit_count H e,Xij_symm L s i]
  refine ⟨?_,sumI_ge (fun j => two (Xij L i j)) s⟩
  unfold unit two; grind

end Ternary.Martin
