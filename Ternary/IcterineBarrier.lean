import Ternary.IcterineSide

/-! A rich direction with at least five singleton occurrences and an opposite pair class. -/
namespace Ternary.Icterine
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def Separated (A : List (Box d)) (j : Fin d) :=
  ∃ v, 2≤(sideList A j (.one v)).length ∧ 4≤(sideList A j (.omitOne v)).length ∧
    Goldcrest.Apart (sideList A j (.one v)) (sideList A j (.omitOne v))

theorem four_cost (h : Mixed A M) (hp : A ≠ []) (c : Cap A) : 2^d<A.length+M.length := by
  have g := capped d _ _ (fun x => by have := h x;omega) c (Quartz.fills h)
  simp [Enough,live,hp] at g
  omega

theorem four_double (h : Double A) (c : Cap A) : 2^d<A.length := by
  have hm : Mixed A [] := by intro x;rw [h x];rfl
  by_cases hp : A≠[]
  · exact four_cost hm hp c
  exact Hoopoe.fine_double h (fun i _ _ g => by
    obtain ⟨b,hb,_⟩ := g.1
    have := List.ne_nil_of_mem hb
    contradiction)

theorem large_side (h : Mixed A M) (hp : A ≠ []) (hn : A.length+M.length≤2^d) :
    ∃ i, Rich A i ∧ 5≤singlesAt A i := by
  apply Classical.byContradiction
  intro e
  apply Nat.not_lt_of_le hn (four_cost h hp ?_)
  intro i hi
  exact Nat.le_of_not_gt (fun s => e ⟨i,hi,s⟩)

theorem split_large (g : Rich A j) (q : 5≤singlesAt A j) : Separated A j := by
  have a : ∃ v, 2≤(sideList A j (.one v)).length := by
    have := split_sides A j
    by_cases x : 2≤(sideList A j (.one 0)).length
    · exact ⟨0,x⟩
    by_cases y : 2≤(sideList A j (.one 1)).length
    · exact ⟨1,y⟩
    exact ⟨2,by omega⟩
  obtain ⟨v,hv⟩ := a
  exact ⟨v,hv,by rw [side_size];exact g.2 v,opposite _ _ _⟩

theorem barrier (h : Mixed A M) (hp : A ≠ []) (hn : A.length+M.length≤2^d) :
    ∃ i, Rich A i ∧ 5≤singlesAt A i ∧ Separated A i := by
  obtain ⟨i,r,s⟩ := large_side h hp hn
  exact ⟨i,r,s,split_large r s⟩

end Ternary.Icterine
