import Ternary.FulvettaInflate

/-! The moving columns are exactly the changing sides of the original panel. -/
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

noncomputable def moving (A : List (Box d)) := sumI (variesAt A)

theorem pair_eq {s t : Side} (h : zed s=0) (k : zed t=0) (q : colour s=colour t) :
    s=t := by
  cases s <;> cases t <;> first | contradiction | exact congrArg Side.omitOne q

theorem swing_iff (p : Panel A) (i : Fin d) :
    swing (A.map omitted) (revIndex i) ↔ Changes A i := by
  constructor
  · rintro ⟨b,m,c,n,e⟩
    obtain ⟨x,u,rfl⟩ := List.mem_map.mp m
    obtain ⟨y,v,rfl⟩ := List.mem_map.mp n
    rw [entry,entry] at e
    exact ⟨x,u,y,v,fun r => e (congrArg colour r)⟩
  rintro ⟨b,m,c,n,e⟩
  refine ⟨_,List.mem_map_of_mem m,_,List.mem_map_of_mem n,?_⟩
  rw [entry,entry]
  rcases p i with k|⟨v,k⟩
  · exact fun u => e (pair_eq (k _ m) (k _ n) u)
  exact (e ((k _ m).trans (k _ n).symm)).elim

theorem moving_rank (p : Panel A) : rank (axes d) (A.map omitted)=moving A := by
  rw [rank,sum_axis]
  simp only [tick,swing_iff p,moving]
  rfl

theorem varies_pair (p : Panel A) (m : a∈A) (q : Changes A x) : zed (axis a x)=0 := by
  rcases p x with k|⟨_,k⟩
  · exact k _ m
  obtain ⟨b,u,c,v,g⟩ := q
  exact (g ((k b u).trans (k c v).symm)).elim

theorem rank_pairs (p : Panel A) (m : a∈A) : moving A≤pairs a := by
  rw [←sumI_pairs]
  apply sumI_mono
  intro i
  rw [variesAt]
  split
  next e =>
    have y := varies_pair p m e
    cases u : axis a i with
    | one _ => rw [u] at y;contradiction
    | omitOne _ => exact Nat.le_refl _
  exact Nat.zero_le _

end Ternary.Fulvetta
