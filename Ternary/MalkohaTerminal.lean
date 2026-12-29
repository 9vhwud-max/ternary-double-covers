import Ternary.MalkohaCohort

/-! A shortest closed list induces a strongly connected graph. -/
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
theorem minimal {s : List (Fin d)} (h : Cohort A s)
    (l : ∀ t, Cohort A t → s.length≤t.length) : Strong A s.get := by
  rintro r ⟨i,y⟩ a
  let p (x : Fin d) := decide (∃ j, r j ∧ s.get j=x)
  let t := s.filter p
  have e (x) : x∈t ↔ x∈s ∧ ∃ j, r j ∧ s.get j=x := by simp [t,p]
  have b : Cohort A t := by
    refine ⟨List.length_pos_of_mem ((e _).mpr ⟨s.get_mem i,i,y,rfl⟩),
      List.filter_sublist.nodup h.diff,fun x z => h.mixed x ((e x).mp z).1,?_⟩
    intro x z k b
    obtain ⟨m,j,u,rfl⟩ := (e x).mp z
    obtain ⟨v,rfl⟩ := (block h).closed j _ b
    exact (e _).mpr ⟨s.get_mem v,v,a _ _ u b,rfl⟩
  have eq : t=s := List.filter_sublist.eq_of_length_le (l t b)
  intro k
  have m : s.get k∈t := by rw [eq];exact s.get_mem k
  obtain ⟨j,x,g⟩ := ((e _).mp m).2
  exact indices h.diff j k g ▸ x

theorem terminal (p : FlareCut.Balanced A) (m : ∃ i, Solo A i) :
    ∃ n, ∃ f : Fin n → Fin d, Block A f ∧ (∀ i, Solo A (f i)) ∧ Strong A f := by
  obtain ⟨s,r⟩ := all_axes p m
  obtain ⟨t,h,l⟩ := shortest r
  exact ⟨t.length,t.get,block h,fun i => h.mixed _ (t.get_mem i),minimal h l⟩

end Ternary.Malkoha
