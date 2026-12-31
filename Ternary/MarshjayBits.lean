import Ternary.CliffwingTemplates

/-! A finite integral on the Boolean cube in function coordinates. -/
namespace Ternary.Marshjay
open Cycle Lift
set_option maxHeartbeats 7030000
set_option maxRecDepth 7036

open Rustywing (Hue)
variable {d : Nat}

abbrev Bits (d : Nat) := Fin d → Bool
abbrev Colors (d : Nat) := Fin d → Hue

def grow {α : Type} (a : α) (x : Fin d → α) : Fin (d+1) → α :=
  fun i => Fin.cases a x i

def cut {α : Type} (x : Fin (d+1) → α) : Fin d → α := fun i => x i.succ

theorem start {α : Type} (a : α) (x : Fin d → α) : grow a x 0=a := by
  simp [grow]

theorem tail {α : Type} (a : α) (x : Fin d → α) (i : Fin d) :
    grow a x i.succ=x i := by
  simp [grow]

theorem restore {α : Type} (x : Fin (d+1) → α) :
    grow (x 0) (cut x)=x := by
  funext i
  cases i using Fin.cases with
  | zero => exact start _ _
  | succ i => exact tail _ _ _

def area : {n : Nat} → (Bits n → Nat) → Nat
  | 0,f => f (fun _ => false)
  | _+1,f => area (fun x => f (grow false x))+area (fun x => f (grow true x))

theorem add (f g : Bits d → Nat) :
    area (fun x => f x+g x)=area f+area g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [area,ih]
    omega

theorem mul (c : Nat) (f : Bits d → Nat) :
    area (fun x => c*f x)=c*area f := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [area,ih,Nat.mul_add]

theorem const (c : Nat) : area (n:=d) (fun _ => c)=2^d*c := by
  induction d with
  | zero => simp [area]
  | succ d ih =>
    simp only [area,ih,Nat.pow_succ]
    grind

theorem mono (f g : Bits d → Nat) (h : ∀ x, f x≤g x) : area f≤area g := by
  induction d with
  | zero => exact h _
  | succ d ih =>
    rw [area,area]
    exact Nat.add_le_add (ih _ _ (fun x => h (grow false x))) (ih _ _ (fun x => h (grow true x)))

end Ternary.Marshjay
