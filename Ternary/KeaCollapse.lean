import Ternary.KeaDiscount

/-! A member with at least six singleton occurrences in the common reserve. -/
namespace Ternary.Kea
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem collapse {R : Fin d → Prop} (p : FlareCut.Balanced A) (u : Reserve A R)
    (q : ∀ y, R y → singlesAt A y≤5) : False := by
  classical
  let T := (List.finRange d).filter (fun a => decide (R a))
  let r := fun a b => decide (Joint A a b)
  have t (a) : a∈T ↔ R a := by simp [T]
  have n : T.Nodup := List.Pairwise.filter _ (List.nodup_finRange d)
  have row (a) : Row A R a (T.filter (r a)) := by
    intro y
    simp only [List.mem_filter,t]
    simp [r]
  have col (a b) : b∈T.filter (fun y => r y a) ↔ R b ∧ Joint A b a := by
    simp only [List.mem_filter,t]
    simp [r]
  have low (x) (hx : x∈T) := lower_degree u q ((t _).mp hx) (row x)
  have high (x) (hx : x∈T) :
      (T.filter (fun y => r y x)).length≤3 := by
    apply bound_inputs p (q _ ((t _).mp hx)) (List.Pairwise.filter _ n)
    exact fun y hy => ((col x y).mp hy).2
  have eq := regular T r low high
  obtain ⟨j,_,_,_,hj,_⟩ := u.four
  obtain ⟨l,g⟩ := eq j ((t _).mpr hj)
  obtain ⟨k,hk,ne,b,hb,x,y⟩ := overlap_of_eq u q hj (row _) l
  obtain ⟨w,hw,e,f⟩ := saturated p (q _ hj) (List.Pairwise.filter (fun y => r y j) n)
    (fun z hz => ((col _ _).mp hz).2) g ne hb x y
  have a := ((col _ _).mp hw).1
  exact no_nested u q a (row w) (eq w ((t _).mpr a)).1 hj hk ne e f

def FiveCap (A : List (Box d)) := ∀ i, Rich A i → singlesAt A i≤5

theorem six_in_reserve (h : Mixed A M) (hp : A≠[]) (hn : A.length+M.length≤2^d) :
    ∃ R, Reserve A R ∧ ∃ i, R i ∧ 6≤singlesAt A i := by
  obtain ⟨R,u⟩ := reserve h hp hn
  refine ⟨R,u,?_⟩
  apply Classical.byContradiction
  intro z
  apply collapse (fun x => by have := h x;omega) u
  exact fun i hi => Nat.le_of_not_gt (fun s => z ⟨i,hi,s⟩)

theorem five_cost (h : Mixed A M) (hp : A≠[]) (c : FiveCap A) : 2^d<A.length+M.length := by
  apply Nat.lt_of_not_ge
  intro e
  obtain ⟨R,u,i,hi,s⟩ := six_in_reserve h hp e
  have := c _ (u.rich _ hi)
  omega

theorem five_double (h : Double A) (c : FiveCap A) : 2^d<A.length := by
  have hm : Mixed A [] := by intro x;rw [h x];rfl
  by_cases hp : A≠[]
  · exact five_cost hm hp c
  exact Hoopoe.fine_double h (fun i _ _ g => by
    obtain ⟨b,hb,_⟩ := g.1
    have := List.ne_nil_of_mem hb
    contradiction)

end Ternary.Kea
