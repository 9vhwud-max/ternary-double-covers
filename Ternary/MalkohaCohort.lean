import Ternary.MalkohaStrong

/-! Find a shortest nonempty closed list of mixed axes. -/
namespace Ternary.Malkoha
open Lower Chart
set_option maxHeartbeats 3040000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Parrotbill Woodswallow
variable {j : Fin (d+1)} {u : Cut} {k n : Nat} {f : Fin n → Fin d}
structure Cohort (A : List (Box d)) (s : List (Fin d)) : Prop where
  used : 0<s.length
  diff : s.Nodup
  mixed : ∀ i∈s, Solo A i
  shut : ∀ i∈s, ∀ j, Weka.Spoke A i j → j∈s

theorem all_axes (p : FlareCut.Balanced A) (z : ∃ i, Solo A i) :
    ∃ s, Cohort A s := by
  let s := (List.finRange d).filter fun i => decide (Solo A i)
  have t (i) : i∈s ↔ Solo A i := by simp [s]
  obtain ⟨i,b⟩ := z
  exact ⟨s,List.length_pos_of_mem ((t i).mpr b),
    List.filter_sublist.nodup (List.nodup_finRange d),fun j a => (t j).mp a,
    fun _ _ j g => (t j).mpr (joint_solo (Weka.to_joint p g))⟩

theorem shortest {s : List (Fin d)} (h : Cohort A s) :
    ∃ r, Cohort A r ∧ ∀ t, Cohort A t → r.length≤t.length := by
  suffices ∀ n, ∀ v : List (Fin d), Cohort A v → v.length=n →
      ∃ r, Cohort A r ∧ ∀ t, Cohort A t → r.length≤t.length from
    this _ s h rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v y a
    by_cases e : ∃ t, Cohort A t ∧ t.length<n
    · obtain ⟨t,r,b⟩ := e
      exact ih _ b t r rfl
    exact ⟨v,y,fun t r => Nat.le_of_not_gt fun b => e ⟨t,r,by omega⟩⟩

variable {s : List (Fin d)}

theorem indices (h : s.Nodup) (i j : Fin s.length) (e : s.get i=s.get j) : i=j := by
  have t := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp h)
  have a : ¬i.val<j.val := fun m => t _ _ i.isLt j.isLt m e
  have b : ¬j.val<i.val := fun m => t _ _ j.isLt i.isLt m e.symm
  omega

theorem block (h : Cohort A s) : Block A s.get :=
  ⟨h.used,indices h.diff,
    fun i j e => List.mem_iff_get.mp (h.shut _ (s.get_mem i) j e)⟩

end Ternary.Malkoha
