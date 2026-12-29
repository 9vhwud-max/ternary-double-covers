import Ternary.EagleowlParity

/-! Recognize a second active class through a missing free position. -/
namespace Ternary.Sapphirefly
open Lower Chart
set_option maxHeartbeats 5000000
set_option maxRecDepth 5006

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j k l : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Blossomhead
variable {D E : Fan d}
open Eagleowl

theorem unit_fan (ha : Appears L r m D) : 1 ≤ weight L r m := by
  have := member_le (appears_mem ha) (onrow L r m)
  rwa [onrow,ite_eq_left ha] at this

theorem unique_fan (he : weight L r m ≤ 1) (ha : Appears L r m D)
    (hb : Appears L r m E) : D = E := by
  have hD := appears_mem ha
  have hE := appears_mem hb
  unfold Eagleowl.weight at he
  generalize fans r L = B at *
  induction B with
  | nil => cases hD
  | cons U B ih =>
    rw [total_cons] at he
    rcases List.mem_cons.mp hD with hD|hD
    · rcases List.mem_cons.mp hE with hE|hE
      · exact hD.trans hE.symm
      have t := member_le hE (onrow L r m)
      rw [← hD,onrow,ite_eq_left ha] at he
      rw [onrow,ite_eq_left hb] at t
      omega
    rcases List.mem_cons.mp hE with hE|hE
    · have t := member_le hD (onrow L r m)
      rw [← hE,onrow,ite_eq_left hb] at he
      rw [onrow,ite_eq_left ha] at t
      omega
    exact ih (by omega) hD hE

theorem negative_present (hu : a ∈ L) (hn : bid r m a < 0) :
    Appears L r m (Free r a.1) := by
  refine ⟨a,hu,?_⟩
  rw [Blossomhead.entry,ite_eq_left ⟨negative_exceptional hn,rfl⟩]
  omega

/-- The rival must be an actual negative term missing a free bit, not a net inequality. -/
def Rival (L : List (Item d)) (r : Point d) (m : Word Bool d) (D : Fan d) :=
  ∃ a ∈ L, bid r m a < 0 ∧ ∃ i, D i ∧ ¬Free r a.1 i

theorem rivals_meet (hv : net L r m D = 2) (ht : Rival L r m D) :
    2 ≤ weight L r m := by
  obtain ⟨a,ha,hn,i,hi,hb⟩ := ht
  have hu : Appears L r m D := Classical.byContradiction fun he => by
    have := absent he
    omega
  by_cases h : weight L r m ≤ 1
  · have e := unique_fan h hu (negative_present ha hn)
    rw [e] at hi
    exact False.elim (hb hi)
  omega

end Ternary.Sapphirefly
