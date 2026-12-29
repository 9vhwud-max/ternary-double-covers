import Ternary.TorrentduckHalf

/-! Two transpositions, with opposite signs on each pair. -/
namespace Ternary.Shortwing
open Lower Chart
set_option maxHeartbeats 3740000
set_option maxRecDepth 4096

open scoped Classical
open Torrentduck
variable {d : Nat} {x : Window d} {s : Cut} {q : Window d}
def other (i j : Fin 3) : Fin 3 :=
  if i≠0 ∧ j≠0 then 0 else if i≠1 ∧ j≠1 then 1 else 2

def perm (i : Fin 3) : Cut → Cut
  | none => some i
  | some j => if i=j then none else some (other i j)

def sign (i : Fin 3) : Cut → Int
  | none => 1
  | some j => if i≠j ∧ j<other i j then 1 else -1

theorem invol (i : Fin 3) (u : Cut) : perm i (perm i u)=u := by
  cases u with
  | none => simp [perm]
  | some j => revert i j;decide +kernel

theorem change_sign (i : Fin 3) (u : Cut) : sign i (perm i u) = -sign i u := by
  cases u with
  | none => simp [perm,sign]
  | some j => revert i j;decide +kernel

theorem sign_sq (i : Fin 3) (u : Cut) : sign i u * sign i u = 1 := by
  cases u with
  | none => rfl
  | some j => revert i j;decide +kernel

theorem sign_ne (i : Fin 3) (u : Cut) : sign i u ≠ 0 := by
  intro h
  have e := sign_sq i u
  simp [h] at e

end Ternary.Shortwing
