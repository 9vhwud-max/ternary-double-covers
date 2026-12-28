import Ternary.FulvettaRank

/-! Read off the exact directed arc count of an arbitrary partial-double panel. -/
namespace Ternary.Fulvetta
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}
open Bustard
variable {G : List (List (Box (d+1)))} {u v : Fin d}
open Bowerbird FiberPair Tilia

theorem avoid_eq {s : Side} {a : Fin 3} (g : zed s=0) : s.hit a=1 ↔ colour s≠a := by
  cases s with
  | one _ => contradiction
  | omitOne v =>
    by_cases t : v=a <;> simp [Side.hit,colour,t,Ne.symm]

theorem pair_zero {s : Side} (g : isPair s=1) : zed s=0 := by
  cases s <;> first | contradiction | rfl

theorem to_edge (p : Panel A) (h : broad A x y) :
    Junco.Edge (A.map omitted) (revIndex x) (revIndex y) := by
  intro u v
  obtain ⟨b,m,g,k⟩ := arc_visible p h u v
  refine ⟨_,List.mem_map_of_mem m,?_,?_⟩
  · rw [entry];exact (avoid_eq (pair_zero (Raven.source_pair p m h))).mp g
  rw [entry];exact (avoid_eq (pair_zero (Raven.target_pair p m h))).mp k

theorem from_edge (p : Panel A) (t : Twice A) (e : x≠y)
    (q : Junco.Edge (A.map omitted) (revIndex x) (revIndex y)) : broad A x y := by
  have l := (swing_iff p x).mp (origin q)
  have r := (swing_iff p y).mp (origin q.symm)
  refine visible_broad p t e ?_
  intro v w
  obtain ⟨u,m,j,k⟩ := q v w
  obtain ⟨b,n,rfl⟩ := List.mem_map.mp m
  rw [entry] at j k
  exact ⟨b,n,(avoid_eq (varies_pair p n l)).mpr j,(avoid_eq (varies_pair p n r)).mpr k⟩

theorem read_mark (p : Panel A) (t : Twice A) (i j : Fin d) :
    mark (A.map omitted) (revIndex i) (revIndex j)=Nighthawk.flag A i j := by
  have g : revIndex i≠revIndex j ∧ Junco.Edge (A.map omitted) (revIndex i) (revIndex j)
      ↔ broad A i j := by
    constructor
    · exact fun e => from_edge p t (fun h => e.1 (congrArg revIndex h)) e.2
    intro b
    refine ⟨fun m => ?_,to_edge p b⟩
    have := rev_inj m;subst j;exact Raven.never_loop _ _ b
  simp only [mark,Nighthawk.flag,g]

theorem edge_count (p : Panel A) (t : Twice A) :
    score (axes d) (A.map omitted)=Raven.arcs A := by
  simp only [score,sum_axis,read_mark p t,Raven.arcs]

end Ternary.Fulvetta
