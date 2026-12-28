import Ternary.RavenGlobal

/-! Transpose the arc count to compare with uniform pair pressure. -/
namespace Ternary.Raven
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

theorem double_count (V : List (List (Box d))) :
    total V arcs=sumI (fun i => sumI (number V i)) := by
  have q (i : Fin d) : sumI (number V i)=total V (fun C => sumI (flag C i)) := by
    exact sumI_swap V (fun j C => flag C i j)
  simp only [q]
  exact (sumI_swap V (fun i C => sumI (flag C i))).symm

theorem uniform (d : Nat) : sumI (fun _ : Fin d => 1)=d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [sumI,ih,Nat.add_comm]

theorem requirement {k : Nat} (u : ∀ i j, i≠j → k≤number V i j) :
    k*(d*d-d)≤total V arcs := by
  let s := (fun _ : Fin d => 1)
  have x := sq s (fun _ => Nat.le_refl _)
  have r : sumI s=d := uniform _
  rw [r] at x
  have v (i j : Fin d) : k*off s i j≤number V i j := by
    unfold off;split
    · simp
    next e => simpa [s] using u i j (Ne.symm e)
  have t := sumI_mono (fun i => sumI_mono (v i))
  simp only [sumI_mul] at t
  rw [double_count,show d*d-d=square s by omega]
  exact t

theorem pair_budget {k : Nat}
    (h : Mixed V.flatten M) (e : Solid V) (p : ∀ C∈V, Panel C)
    (u : ∀ i j, i≠j → k≤number V i j) :
    34*(k*(d*d-d))+12*groups V+6*volume M≤6*3^d+12*V.flatten.length := by
  have := requirement u
  have := global_bound h e p
  omega

end Ternary.Raven
