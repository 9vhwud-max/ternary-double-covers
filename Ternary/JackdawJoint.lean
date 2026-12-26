import Ternary.JackdawTest

/-! Two distinct targets force both reverse arrows in a complete triple. -/
namespace Ternary.Jackdaw
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}

variable {R : Fin d → Prop}

theorem complete_basin (r : Basin A R) (n : ∀ j, R j → ¬Thin A j)
    {j i : Fin d} (rj : R j) (ri : R i) (ne : j≠i) : Joint A j i := by
  apply Classical.byContradiction
  intro no
  apply n _ rj
  intro a b g h
  have x : i≠a := fun e => no (e ▸ g)
  have y : i≠b := fun e => no (e ▸ h)
  have t := r.small j i a b rj ri (r.closed _ _ rj g) (r.closed _ _ rj h)
    ne (joint_ne g) x
  rcases t with e|e|e
  · exact (joint_ne h e.symm).elim
  · exact (y e.symm).elim
  exact e.symm

theorem two_targets {i : Fin (d+1)} (h : ¬Thin L i) :
    ∃ j k, j≠k ∧ Joint L i (old i j) ∧ Joint L i (old i k) := by
  apply Classical.byContradiction;intro n
  apply h
  intro a b p q
  obtain ⟨j,rfl⟩ := old_onto i a (Ne.symm (joint_ne p))
  obtain ⟨k,rfl⟩ := old_onto i b (Ne.symm (joint_ne q))
  by_cases e : j=k
  · rw [e]
  exact (n ⟨j,k,e,p,q⟩).elim

theorem strong_free (ih : Stage d) (p : FlareCut.Balanced L) (s : Series L)
    {R : Fin (d+1) → Prop} (r : Basin L R) (n : ∀ j, R j → ¬Thin L j)
    {i : Fin (d+1)} (ri : R i) (h : Each L U i) :
    Enough (singles L i) (singles U i) 2 := by
  obtain ⟨j,k,ne,a,b⟩ := two_targets (n _ ri)
  have rj := r.closed _ _ ri a
  have rk := r.closed _ _ ri b
  have c := child_free L i
  have t := ih.duo _ _ (LimeFree.evenSingles p i) (descend_series c s) j k ne
    (other r c ri rj rk ne) (other r c ri rk rj (Ne.symm ne))
    (reverse_tri (complete_basin r n rj ri (old_ne i j)))
    (reverse_tri (complete_basin r n rk ri (old_ne i k)))
    (under_three r ri rj rk ne p h)
  unfold Enough live
  split <;> omega

end Ternary.Jackdaw
