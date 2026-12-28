import Ternary.SparrowhawkLedger

/-! The actual ordinary intersection graph is determined by the singleton labels. -/
namespace Ternary.Sparrowhawk
open Lower Chart
set_option maxHeartbeats 2670000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot Sungrebe
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}
variable {b c : Box d}
open scoped Classical

theorem class_pair (g : ∀ C∈A, OneLabel C) (he : ∀ C∈A, Twice C)
    (hr : ∀ z, tally A.flatten z≤2) (hb : b∈A.flatten) (hc : c∈A.flatten)
    (hm : Meet b c) : label b=label c := by
  obtain ⟨z,h1,h2⟩ := hm
  induction A with
  | nil => cases hb
  | cons C A ih =>
    have ht := he C List.mem_cons_self
    have hh (y) := hr y
    simp only [List.flatten_cons,joined] at hh
    have hv := hh z
    have hz := ht z
    rw [List.flatten_cons] at hb hc
    rcases List.mem_append.mp hb with hB|hB <;> rcases List.mem_append.mp hc with hC|hC
    · obtain ⟨e,hq⟩ := (g C List.mem_cons_self).2
      exact (hq _ hB).trans (hq _ hC).symm
    · have := tally_mem hB h1
      have := tally_mem hC h2
      omega
    · have := tally_mem hB h1
      have := tally_mem hC h2
      omega
    exact ih (fun _ u => g _ (List.mem_cons_of_mem _ u))
      (fun _ u => he _ (List.mem_cons_of_mem _ u)) (fun y => by have := hh y;omega) hB hC

/-- A geometric conclusion with no restriction on template count. -/
theorem intersection (h : DawnMix.Mixed L M) (hu : Unique L) (hb : b∈L) (hc : c∈L) :
    Meet b c ↔ label b=label c := by
  obtain ⟨A,hp,hs,hh⟩ := peel (even (mixed_even h)) hu
  have ht : DawnMix.Mixed A.flatten M := by
    intro z
    rw [←Rosefinch.perm_hit hp]
    exact h z
  constructor
  · exact class_pair hh (fun _ v => Rosefinch.all_twice ht hs v)
      (fun y => by have := ht y;omega) (hp.mem_iff.mp hb) (hp.mem_iff.mp hc)
  intro he
  exact meet_template (own b) (by rw [he]; exact own c)

end Ternary.Sparrowhawk
