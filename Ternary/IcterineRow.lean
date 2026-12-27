import Ternary.IcterineAverage

/-! Choose an ordinary singleton direction with few exits. -/
namespace Ternary.Icterine
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def ExitSet (A : List (Box d)) (j : Fin d) (T : List (Fin d)) :=
  ∀ k, Joint A j k → k∈T

theorem two_targets (p : FlareCut.Balanced A) (cap : Cap A)
    (h : ∀ i, Solo A i → Rich A i) (s : ∃ i, Solo A i) :
    ∃ i, Rich A i ∧ ∃ T, ExitSet A i T ∧ T.length≤2 ∧ ∀ k∈T, Rich A k := by
  classical
  let T := (List.finRange d).filter (fun a => decide (Solo A a))
  let r := fun a b => decide (Joint A a b)
  have t (a) : a∈T ↔ Solo A a := by simp [T]
  obtain ⟨a,ha⟩ := s
  have n : T.Nodup := List.Pairwise.filter _ (List.nodup_finRange d)
  have bound (x) (hx : x∈T) : (T.filter (fun y => r y x)).length≤2 := by
    apply col_bound p (cap x (h x ((t x).mp hx))) (List.Pairwise.filter _ n)
    intro y hy
    exact of_decide_eq_true (List.mem_filter.mp hy).2
  obtain ⟨i,hi,co⟩ := select_row T r (List.ne_nil_of_mem ((t a).mpr ha)) bound
  refine ⟨i,h _ ((t _).mp hi),T.filter (r i),?_,co,?_⟩
  · intro k g
    exact List.mem_filter.mpr ⟨(t _).mpr (joint_solo g),decide_eq_true g⟩
  intro k hk
  exact h k ((t _).mp (List.mem_filter.mp hk).1)

theorem light_or_all :
    (∃ i, Solo A i ∧ ∃ v, pop A i v≤3) ∨ (∀ i, Solo A i → Rich A i) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro e i hi
  refine ⟨hi,fun v => ?_⟩
  exact Nat.lt_of_not_ge (fun x => e ⟨i,hi,v,x⟩)

end Ternary.Icterine
