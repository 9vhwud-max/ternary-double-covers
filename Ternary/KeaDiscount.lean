import Ternary.KeaRegular

/-! A nested pair of targets saves at least one purchase. -/
namespace Ternary.Kea
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


variable {R : Fin d → Prop} {T : List (Fin d)}

def Row (A : List (Box d)) (R : Fin d → Prop) (j : Fin d) (T : List (Fin d)) :=
  ∀ y, y∈T ↔ R y ∧ Joint A j y

theorem row_merge (q : ∀ y, R y → singlesAt A y≤5) (a : Row A R j T) :
    ∃ D, D.length≤T.length ∧ Sponsors A R j D := by
  apply merge T
  · exact fun y hy => q _ ((a _).mp hy).1
  exact fun y hy g => ⟨y,(a y).mpr ⟨hy,g⟩,inside_self _ _⟩

theorem lower_degree (u : Reserve A R) (q : ∀ y, R y → singlesAt A y≤5)
    (h : R j) (a : Row A R j T) : 3≤T.length := by
  obtain ⟨D,t,g⟩ := row_merge q a
  exact Nat.le_trans (u.prices j h (Nat.le_trans (q j h) (by decide)) D g) t

theorem overlap_of_eq (u : Reserve A R) (q : ∀ y, R y → singlesAt A y≤5)
    (h : R j) (a : Row A R j T) (l : T.length=3) :
    ∃ k, R k ∧ j≠k ∧ ∃ b∈A, (∃ v, axis b j=.one v) ∧ ∃ w, axis b k=.one w := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨D,t,g⟩ := row_merge q a
  have x : Separate A R j := by
    intro b hb tj k hk ne tk
    exact hn ⟨k,hk,ne.symm,b,hb,tj,tk⟩
  have := u.firm_prices _ h x D g
  omega

theorem no_nested {x : Fin d} (u : Reserve A R) (q : ∀ y, R y → singlesAt A y≤5)
    (h : R x) (a : Row A R x T) (l : T.length=3)
    (hj : R j) (hk : R k) (ne : j≠k) (e : Joint A x j) (f : Inside A j k) : False := by
  let V := T.filter (fun y => decide (y≠j))
  have t : V.length<T.length := drop_size ((a _).mpr ⟨hj,e⟩)
  have b (y) (hy : y∈V) : singlesAt A y≤5 := q _ ((a _).mp (List.mem_filter.mp hy).1).1
  have good (y) (hy : R y) (g : Joint A x y) : ∃ z∈V, Inside A y z := by
    by_cases eq : y=j
    · subst y
      exact ⟨k,List.mem_filter.mpr ⟨(a _).mpr ⟨hk,extension f e⟩,decide_eq_true ne.symm⟩,f⟩
    exact ⟨y,List.mem_filter.mpr ⟨(a _).mpr ⟨hy,g⟩,decide_eq_true eq⟩,inside_self _ _⟩
  obtain ⟨D,hD,xD⟩ := merge V b good
  have := u.prices _ h (Nat.le_trans (q _ h) (by decide)) D xD
  omega

end Ternary.Kea
