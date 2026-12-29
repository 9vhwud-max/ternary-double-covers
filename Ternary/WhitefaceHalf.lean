import Ternary.NestingbirdCut

/-! Cut an arbitrary coordinate without renaming any other coordinate. -/
namespace Ternary.Whiteface
open Lower Chart
set_option maxHeartbeats 5150000
set_option maxRecDepth 5156

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Skylarkfinch
variable {q : Panel d}

open Crimsonchat
open Hawkeagle
open Canopybird
open Graywing
open Whydah
open Quelea
open Nestingbird

def whole : (d : Nat) → Panel d
  | 0 => .endp
  | d+1 => .keep (whole d)

def cut : {d : Nat} → Fin d → Bool → Panel d
  | 0, i, _ => Fin.elim0 i
  | d+1, i, t => Fin.cases (.fix t (whole d)) (fun j => .keep (cut j t)) i

theorem uncut (r : Point d) (b : Box d) (m : Word Bool d) :
    inside (whole d) m = 1 ∧ scalar (whole d) r b = 1 ∧
    left (whole d) = d ∧ ones (whole d) = 0 := by
  induction d with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ d ih =>
    obtain ⟨u,v,w,y⟩ := ih r.2 b.2 m.2
    exact ⟨u,v,congrArg Nat.succ w,y⟩

def vacant : (d : Nat) → Box d
  | 0 => ()
  | d+1 => (.one 0,vacant d)

def blank : (d : Nat) → Word Bool d
  | 0 => ()
  | d+1 => (false,blank d)

theorem halves (i : Fin d) (t : Bool) (r : Point d) (b : Box d) (m : Word Bool d) :
    inside (cut i t) m = (if axis m i = t then 1 else 0) ∧
    scalar (cut i t) r b = cell (axis r i) (axis b i) t ∧
    left (cut i t) + 1 = d ∧ ones (cut i t) ≤ 1 := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero =>
      obtain ⟨u,v,w,y⟩ := uncut r.2 b.2 m.2
      change (if m.1 = t then inside (whole d) m.2 else 0) =
        (if m.1 = t then 1 else 0) ∧
        cell r.1 b.1 t * scalar (whole d) r.2 b.2 = cell r.1 b.1 t ∧
        left (whole d) + 1 = d+1 ∧ (if t then ones (whole d)+1 else ones (whole d)) ≤ 1
      rw [u,v,Int.mul_one,w,y]
      cases t <;> simp
    | succ j =>
      obtain ⟨u,v,w,y⟩ := ih j r.2 b.2 m.2
      exact ⟨u,v,congrArg Nat.succ w,y⟩

theorem dim (i : Fin d) (t : Bool) :
    left (cut i t) < d ∧ ones (cut i t) ≤ 1 := by
  have ht := (halves i t (plain d) (vacant d) (blank d)).2.2
  exact ⟨by omega,ht.2⟩

end Ternary.Whiteface
