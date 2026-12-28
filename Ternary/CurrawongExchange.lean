import Ternary.ShoebillRecords

/-! Transpose the first two coordinates with the remainder kept in the same order. -/
namespace Ternary.Currawong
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
open Bowerbird Shoebill
variable {U : List (List (Box (d+2)))} {C : List (Box (d+2))}

def sndIndex (d : Nat) := (0 : Fin (d+1)).succ

def flip (d : Nat) : Order (d+2) where
  read := Nighthawk.exchange 0 (sndIndex d)
  back := Nighthawk.exchange 0 (sndIndex d)
  left := undo _ _
  right := undo _ _

theorem start (d : Nat) : (flip d).read 0=sndIndex d := by
  simp [flip,Nighthawk.exchange]

theorem second_start (d : Nat) : (flip d).read (sndIndex d)=0 := by
  simp [flip,Nighthawk.exchange,sndIndex]

theorem tail_start (j : Fin d) : (flip d).read j.succ.succ=j.succ.succ := by
  have a : j.succ.succ≠0 := Fin.succ_ne_zero _
  have b : j.succ.succ≠sndIndex d := fun e => Fin.succ_ne_zero j (Fin.succ_inj.mp e)
  simp only [flip,Nighthawk.exchange,ite_eq_right a,ite_eq_right b]

theorem recover {α : Type} {b c : Word α d} (h : ∀ i, axis b i=axis c i) : b=c := by
  induction d with
  | zero => cases b;cases c;rfl
  | succ n ih =>
    exact Prod.ext (h 0) (ih (fun i => h i.succ))

def turn {α : Type} (w : Word α (d+2)) : Word α (d+2) := (w.2.1,w.1,w.2.2)

theorem switched {α : Type} (b : Word α (d+2)) :
    reorder (flip d).read b=turn b := by
  apply recover
  intro i
  rw [read_at]
  cases i using Fin.cases with
  | zero => rw [start];rfl
  | succ i =>
    cases i using Fin.cases with
    | zero => rw [show (0 : Fin (d+1)).succ=sndIndex d from rfl,second_start];rfl
    | succ j => rw [tail_start];rfl

end Ternary.Currawong
