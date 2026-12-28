import Ternary.CurrawongDual

/-! Only a panel with all six columns of pair type can use the special credit. -/
namespace Ternary.Currawong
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
open Bowerbird Shoebill
variable {U : List (List (Box (d+2)))} {C : List (Box (d+2))}

/-- A credit is used only by a nonempty panel with no singleton column. -/
noncomputable def bonus (A : List (Box d)) :=
  if A≠[] ∧ sumI (pin A)=0 then 140 else 0

theorem bonus_iff (p : Panel A) (m : a∈A) :
    bonus A=140 ↔ pairs a=d := by
  have t := pins p m
  have e : A≠[] := List.ne_nil_of_mem m
  by_cases q : sumI (pin A)=0 <;> simp [bonus,e,q] <;> omega

theorem all_pairs_at (p : Panel A) (m : a∈A) (v : bonus A=140) (j : Fin d) :
    zed (axis a j)=0 := by
  have q := (bonus_iff p m).mp v
  have t := pins p m
  have y : pin A j≤sumI (pin A) := by
    have g (i : Fin d) : pin A j*(if i=j then 1 else 0)≤pin A i := by
      by_cases h : i=j <;> simp [h]
    have z := sumI_mono g
    rwa [sumI_mul,sumI_delta,Nat.mul_one] at z
  rw [pin_value p m] at y
  omega

theorem meet_bonus (p : Panel A) (s : Panel B) (m : a∈A) (n : b∈B)
    (r : bonus A=140) (t : bonus B=140) : ∃ y : Point d, hit a y=1 ∧ hit b y=1 := by
  have h (i : Fin d) := meet_pairs (axis a i) (axis b i)
    (all_pairs_at p m r i) (all_pairs_at s n t i)
  let u := fun i => Classical.choose (h i)
  refine ⟨fromTable u,(all_entries _ _).mpr ?_,(all_entries _ _).mpr ?_⟩
  · intro i;rw [returns];exact (Classical.choose_spec (h i)).1
  intro i;rw [returns];exact (Classical.choose_spec (h i)).2

end Ternary.Currawong
