import Ternary.SittellaCut

/-! All neighbours of unmarked windows retain a link to the hint. -/
namespace Ternary.Sittella
open Lower Chart
set_option maxHeartbeats 4040000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
theorem survive (h : CometCore.Twice L) (n : count L x=0) (m : Mark a b x)
    (d : Thin L y) (z : Apex L a b p y) (w : Change a b y x) : Mark a p x := by
  by_cases r : Mark b p x
  · exact w.carryover r z.2.2.2.2.2.2.1.2.1
  apply Classical.byContradiction
  intro t
  obtain ⟨u,v,l,_,j,k,⟨a0,b0,c0⟩,_⟩ := z
  obtain ⟨A,q,i1,i2,i3⟩ := endpoints h d u v a0
  have lp : p∈A := List.mem_of_ne_of_mem (Ne.symm k)
    (List.mem_of_ne_of_mem (Ne.symm j) (q.mem_iff.mp l))
  obtain ⟨F,i,f,_,_,b1⟩ := w
  let P (c) := if F c=F a then 1 else 0
  have unequal : P a≠P b := by simp [P,Ne.symm (Whimbrel.diff f)]
  have mono (s t) (v : Mark s t x) (g : ¬Mark s t y) : P s=P t := by
    have e := Whimbrel.same (b1 s t v).1 (fun z => g ((b1 s t v).2 z))
    simp [P,e]
  refine cut h n q m P (fun z => by unfold P;split <;> decide) unequal ?_ ?_ ?_
  · intro s l1 a1
    exact mono _ _ a1 (fun b1 => t ((single lp b0 i1 l1 b1) ▸ a1))
  · intro s l1 a1
    exact mono _ _ a1 (fun b1 => r ((single lp c0 i2 l1 b1) ▸ a1))
  intro s l1 t l2 a1
  apply mono _ _ a1
  intro w
  have e : s∈L := q.mem_iff.mpr (by simp [l1])
  have g : oddHit y s≤count L y := member _ e
  have := CometInd.incident l1 y
  have := member (lit y s) l2
  have := d.1
  unfold Mark at w
  omega

theorem keep_both (h : CometCore.Twice L) (n : count L x=0) (m : Mark a b x)
    (d : Thin L y) (z : Apex L a b p y) (w : Change a b y x) : Facet a b p x :=
  ⟨m,survive h n m d z w,survive h n (mark_rev m) d (flip_tip z) w.rev⟩

theorem safe (h : CometCore.Twice L) (n : count L x=0) (a b : Box d) : Safe L a b x := by
  rintro p ⟨y,e,d,z⟩
  have m := near_mark e z.2.2.2.2.2.2.1.1
  refine ⟨m,?_⟩
  rcases e with rfl|e
  · exact .inl z.2.2.2.2.2.2.1.2.1
  rcases orient e m with w|w
  · exact w.agree z.2.2.2.2.2.2.1
  exact .inl (survive h n m d z w)

end Ternary.Sittella
