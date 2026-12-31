import Ternary.MarshjayTranslation

/-! Elementary edits and a path through any finite word. -/
namespace Ternary.Larkjay
open Cycle Lift
set_option maxHeartbeats 7040000
set_option maxRecDepth 7046

open Rustywing (Hue)
open Marshjay
variable {d : Nat}

variable {α β : Type}

def put (x : Fin d → α) (i : Fin d) (a : α) : Fin d → α :=
  fun j => if j=i then a else x j

theorem self (x : Fin d → α) (i : Fin d) (a : α) : put x i a i=a := by
  simp [put]

theorem other (x : Fin d → α) {i j : Fin d} (a : α) (h : j≠i) :
    put x i a j=x j := by simp [put,h]

theorem same (x : Fin d → α) (i : Fin d) : put x i (x i)=x := by
  funext j
  by_cases h : j=i <;> simp [put,h]

theorem twice (x : Fin d → α) (i : Fin d) (a b : α) :
    put (put x i a) i b=put x i b := by
  funext j
  by_cases h : j=i <;> simp [put,h]

theorem swap (x : Fin d → α) {i j : Fin d} (h : i≠j) (a b : α) :
    put (put x i a) j b=put (put x j b) i a := by
  funext m
  by_cases q : m=i
  · subst m; simp [put,h]
  simp [put,q]

def path (x y : Fin d → α) (n : Nat) : Fin d → α :=
  fun i => if i.val<n then y i else x i

theorem step (x y : Fin d → α) {n : Nat} (h : n<d) :
    path x y (n+1)=put (path x y n) ⟨n,h⟩ (y ⟨n,h⟩) := by
  funext i
  by_cases e : i=⟨n,h⟩
  · subst i; simp [put,path]
  have m : i.val≠n := fun p => e (Fin.ext p)
  have t : i.val<n+1 ↔ i.val<n := by omega
  simp [put,e,path,t]

end Ternary.Larkjay
