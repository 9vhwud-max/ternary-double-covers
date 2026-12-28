import Ternary.FulvettaSpectrum

/-! Match the natural-number axes of omission words with the original finite indices. -/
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

def colour : Side → Fin 3
  | .one v | .omitOne v => v

def revIndex (i : Fin d) := d-1-i.val

theorem rev_succ (i : Fin d) : revIndex i.succ=revIndex i := by
  unfold revIndex;rw [Fin.val_succ];omega

theorem rev_inj (h : revIndex x=revIndex y) : x=y := by
  apply Fin.ext;unfold revIndex at h;omega

theorem sum_axis (f : Nat → Nat) (n : Nat) :
    total (axes n) f=sumI (n:=n) (fun i => f (revIndex i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [axes,total_cons,ih,sumI]
    simp only [rev_succ,show revIndex (0 : Fin (n+1))=n from rfl]

theorem expand (b : Box (d+1)) :
    omitted b=FiberPair.put (omitted b.2) d (colour b.1) := by
  obtain ⟨s,t⟩ := b
  cases s <;> rfl

theorem entry (b : Box d) (i : Fin d) :
    omitted b (revIndex i)=colour (axis b i) := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [expand]
    cases i using Fin.cases with
    | zero => exact ite_eq_left rfl
    | succ j =>
      rw [rev_succ,FiberPair.put,ite_eq_right (show n≠revIndex j from by unfold revIndex;omega)]
      exact ih b.2 j

theorem omit_step (b : Box (d+1)) (w : W) :
    hitOn (axes (d+1)) (omitted b) w=
      if colour b.1=w d then 0 else hitOn (axes d) (omitted b.2) w := by
  have g : Agree (axes d) (omitted b) (omitted b.2) := by
    intro i m;have := axes_mem.mp m
    rw [expand];exact ite_eq_right (by omega : d≠i)
  rw [axes,hitOn,agree_hit g]
  have r : omitted b d=colour b.1 := entry b 0
  rw [r]

end Ternary.Fulvetta
