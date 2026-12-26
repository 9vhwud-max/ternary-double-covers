import Ternary.MurreSolve

/-! Separating the auxiliary coordinates from the original word. -/
namespace Ternary.Murre
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Lapwing
open scoped Classical
variable {d k m : Nat} {α : Type}

/-- Prepend the k auxiliary coordinates to the d original coordinates. -/
def glue : {k : Nat} → Word α k → Word α d → Word α (d+k)
  | 0,_,z => z
  | _+1,p,z => (p.1,glue p.2 z)

def pref (d : Nat) : (k : Nat) → Word α (d+k) → Word α k
  | 0,_ => ()
  | k+1,z => (z.1,pref d k z.2)

def suffix (d : Nat) : (k : Nat) → Word α (d+k) → Word α d
  | 0,z => z
  | k+1,z => suffix d k z.2

theorem divide (d k : Nat) (z : Word α (d+k)) : glue (pref d k z) (suffix d k z) = z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (z.1,glue (pref d k z.2) (suffix d k z.2)) = _
    rw [ih]; rfl

theorem pref_glue (a : Word α k) (b : Word α d) : pref d k (glue a b) = a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (a.1,pref d k (glue a.2 b)) = _
    rw [ih]; rfl

theorem suffix_glue (a : Word α k) (b : Word α d) : suffix d k (glue a b) = b := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih a.2

theorem hit_glue (a : Box k) (b : Box d) (x : Point k) (y : Point d) :
    hit (glue a b) (glue x y) = hit a x * hit b y := by
  induction k with
  | zero => exact (Nat.one_mul _).symm
  | succ k ih =>
    change a.1.hit x.1 * hit (glue a.2 b) (glue x.2 y) =
      a.1.hit x.1 * hit a.2 x.2 * hit b y
    rw [ih,Nat.mul_assoc]

theorem vol_glue (a : Box k) (b : Box d) (x : Window k) (y : Window d) :
    vol (glue x y) (glue a b) = vol x a * vol y b := by
  induction k with
  | zero => exact (Nat.one_mul _).symm
  | succ k ih =>
    change overlap x.1 a.1 * vol (glue x.2 y) (glue a.2 b) =
      overlap x.1 a.1 * vol x.2 a.2 * vol y b
    rw [ih,Nat.mul_assoc]

end Ternary.Murre
