import Ternary.IcterineFloor

/-! Side multiplicities and edges in the disjointness graph. -/
namespace Ternary.Icterine
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def sideList (A : List (Box d)) (j : Fin d) (s : Side) :=
  A.filter (fun b => decide (axis b j=s))

theorem side_size (A : List (Box d)) (j : Fin d) (s : Side) :
    (sideList A j s).length=total A (fun b => if axis b j=s then 1 else 0) := by
  unfold sideList
  rw [←count_filter]
  simp

theorem split_sides (A : List (Box d)) (j : Fin d) :
    (sideList A j (.one 0)).length+(sideList A j (.one 1)).length+
      (sideList A j (.one 2)).length=singlesAt A j := by
  simp only [side_size,←total_plus,singlesAt]
  apply congrArg (total A)
  funext b
  cases axis b j <;> rename_i a <;> revert a <;> decide +kernel

theorem hit_axis {b : Box d} {x : Point d} (h : hit b x=1) (j : Fin d) :
    (axis b j).hit (axis x j)=1 := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    cases j using Fin.cases with
    | zero => exact (Goldcrest.hit_split h).1
    | succ k => exact ih (Goldcrest.hit_split h).2 k

theorem opposite (A : List (Box d)) (j : Fin d) (v : Fin 3) :
    Goldcrest.Apart (sideList A j (.one v)) (sideList A j (.omitOne v)) := by
  intro b hb c hc z
  have eb : axis b j=.one v := of_decide_eq_true (List.mem_filter.mp hb).2
  have ec : axis c j=.omitOne v := of_decide_eq_true (List.mem_filter.mp hc).2
  obtain ⟨x,u,w⟩ := z
  have e := hit_axis u j
  have g := hit_axis w j
  simp [eb,Side.hit] at e
  simp [ec,Side.hit,e] at g

end Ternary.Icterine
