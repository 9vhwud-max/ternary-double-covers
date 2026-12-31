import Ternary.TraceLoneOrder

/-! Binary and ternary grids in head-first coordinates. -/
namespace Ternary.TraceShell
open Cycle Lift
set_option maxHeartbeats 10370000
set_option maxRecDepth 10376

open TraceLine (Pt Hit Even here there)
open TraceList (Null Total Free Linear)
variable {n : Nat} {x y : Pt n} {a b : Fin 3} {t : Fin n}
variable {B D : List (Pt n)} {F : Pt n → Bool}
def grow (a : Fin 3) (x : Pt n) : Pt (n+1) :=
  Fin.cases (motive:=fun _ => Fin 3) a x

@[simp] theorem head (a : Fin 3) (x : Pt n) : grow a x 0=a := rfl

@[simp] theorem tail (a : Fin 3) (x : Pt n) (i : Fin n) : grow a x i.succ=x i := by
  simp [grow]

theorem parts (z : Pt (n+1)) : grow (z 0) (fun i => z i.succ)=z := by
  funext i
  cases i using Fin.cases <;> simp

def grid : (n : Nat) → List (Pt n)
  | 0 => [fun i => Fin.elim0 i]
  | n+1 => (grid n).map (grow 0) ++ (grid n).map (grow 1)

def cube : (n : Nat) → List (Pt n)
  | 0 => [fun i => Fin.elim0 i]
  | n+1 => (cube n).map (grow 0) ++ (cube n).map (grow 1) ++ (cube n).map (grow 2)

theorem size (n : Nat) : (grid n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [grid,List.length_append,List.length_map,List.length_map,ih,Nat.pow_succ]
    omega

end Ternary.TraceShell
