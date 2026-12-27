import Ternary.KeaOffers

/-! Matching incoming and outgoing prices forces regularity. -/
namespace Ternary.Kea
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem eq_of_le {α : Type} {T : List α} {f g : α → Nat}
    (p : ∀ a∈T, f a≤g a) (q : total T g≤total T f) : ∀ a∈T, f a=g a := by
  induction T with
  | nil => simp
  | cons t T ih =>
    have u := p t List.mem_cons_self
    have m (a) (ha : a∈T) : f a≤g a := p a (List.mem_cons_of_mem t ha)
    have h : total T f≤total T g := by apply total_le;exact m
    rw [total_cons,total_cons] at q
    intro a ha
    rcases List.mem_cons.mp ha with e|e
    · subst a;omega
    exact ih m (by omega) a e

theorem regular {α : Type} (T : List α) (r : α → α → Bool)
    (lo : ∀ x∈T, 3≤(T.filter (r x)).length)
    (hi : ∀ x∈T, (T.filter (fun y => r y x)).length ≤ 3) :
    ∀ x∈T, (T.filter (r x)).length=3 ∧ (T.filter (fun y => r y x)).length=3 := by
  have t := transpose T T (fun a b => if r a b then 1 else 0)
  simp only [count_filter] at t
  have a : total T (fun _ => 3)≤total T (fun x => (T.filter (r x)).length) := by
    apply total_le;exact lo
  have b : total T (fun x => (T.filter (fun y => r y x)).length)≤total T (fun _ => 3) := by
    apply total_le;exact hi
  intro x hx
  exact ⟨(eq_of_le lo (by rw [t];exact b) x hx).symm,eq_of_le hi (by rw [←t];exact a) x hx⟩

theorem inside_self (A : List (Box d)) (j : Fin d) : Inside A j j := fun _ _ t => t

theorem drop_size {α : Type} [DecidableEq α] {T : List α} {j : α} (h : j∈T) :
    (T.filter (fun a => decide (a≠j))).length < T.length := by
  induction T with
  | nil => cases h
  | cons a T ih =>
    by_cases t : a=j
    · subst a
      have := List.length_filter_le (fun a => decide (a≠j)) T
      simp only [List.filter_cons,show decide (j≠j)=false from by simp,
        Bool.false_eq_true,ite_false,List.length_cons]
      omega
    have := ih ((List.mem_cons.mp h).resolve_left (Ne.symm t))
    simp only [List.filter_cons,decide_eq_true t,ite_true,List.length_cons]
    omega

end Ternary.Kea
