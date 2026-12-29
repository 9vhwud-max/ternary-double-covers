import Ternary.GuiraExclusion

/-! A binary rectangle on the letter points, seen on every partial assignment. -/
namespace Ternary.Fieldfare
open Lower Chart
set_option maxHeartbeats 3190000
set_option maxRecDepth 4096

open Greylag Rosella Rufous Cisticola Songlark
variable {n : Nat} {p : Crane.Cuts n → Nat} {X Y : Crane.Cuts n} {i : Fin n}
variable {c : Fin n → Fin 3}
def flag (a : Fin 3) (v : Cut) : Nat := if v=none ∨ v=some a then 0 else 1

def unitBox (c : Fin n → Fin 3) : Crane.Cuts n → Nat
  | [] => 1
  | (i,v)::X => flag (c i) v * unitBox c X

theorem flags (a : Fin 3) : Greylag.four (flag a)=2 := by revert a;decide

theorem bound (c : Fin n → Fin 3) (X : Crane.Cuts n) : unitBox c X≤1 := by
  induction X with
  | nil => exact Nat.le_refl _
  | cons y Y ih =>
    obtain ⟨i,u⟩ := y
    rw [unitBox]
    unfold flag;split <;> simp [ih]

theorem split_box (c : Fin n → Fin 3) (X : Crane.Cuts n) (i : Fin n) :
    Greylag.four (fun v => unitBox c ((i,v)::X))=2*unitBox c X := by
  simp only [Greylag.four,unitBox,←Nat.add_mul]
  exact congrArg (fun z => z*unitBox c X) (flags (c i))

theorem perm (c : Fin n → Fin 3) (e : X.Perm Y) : unitBox c X=unitBox c Y := by
  induction e with
  | nil => rfl
  | cons x _ ih => cases x;rw [unitBox,unitBox,ih]
  | swap x y s => cases x;cases y;rw [unitBox,unitBox,unitBox,unitBox,Nat.mul_left_comm]
  | trans _ _ u v => exact u.trans v

theorem stars (c : Fin n → Fin 3) (x : Trogon.Starred X) : unitBox c X=0 := by
  obtain ⟨j,y⟩ := x
  rw [perm c (List.perm_cons_erase y),unitBox]
  simp [flag]

end Ternary.Fieldfare
