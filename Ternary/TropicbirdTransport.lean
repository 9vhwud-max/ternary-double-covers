import Ternary.TropicbirdLinear

/-! Transporting the mixed equation to the coefficient tests. -/
namespace Ternary.Tropicbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

theorem at_constant (v : Form d) (j a : Nat) :
    contract v j (fun _ => a) = a * mass v j := by
  induction d generalizing j with
  | zero => cases j <;> simp [contract,mass]
  | succ d ih =>
    cases j with
    | zero =>
      rw [contract,mass]
      simp only [ih]
      rw [tri_const]
      unfold cc
      grind
    | succ j =>
      rw [contract,mass]
      simp only [ih]
      rw [tri_const v.1.1,tri_const v.1.2]
      unfold cc ll
      grind

theorem scaled (v : Form d) (j a : Nat) (f : Point d → Nat) :
    contract v j (fun x => a * f x) = a * contract v j f := by
  induction d generalizing j with
  | zero => cases j <;> simp [contract]
  | succ d ih =>
    cases j <;> simp only [contract,ih,tri_scale,Nat.mul_add]

theorem sum_contract (v : Form d) (j : Nat) (f g : Point d → Nat) :
    contract v j (fun x => f x + g x) = contract v j f + contract v j g := by
  induction d generalizing j with
  | zero => cases j <;> simp [contract]
  | succ d ih =>
    cases j <;> simp only [contract,ih,tri_add]
    omega

theorem at_box (v : Form d) (b : Box d) (j : Nat) :
    contract v j (fun x => hit b x) = run v b j := by
  induction d generalizing j with
  | zero => cases j <;> simp [contract,run,hit]
  | succ d ih => cases j <;> simp only [contract,hit,scaled,ih,tri_pull,run,co,li]

theorem at_list (L : List (Item d)) (v : Form d) (j : Nat) :
    contract v j (fun x => weighted L (fun b => hit b x)) =
      weighted L (fun b => run v b j) := by
  induction L with
  | nil => simp [wnil,at_constant]
  | cons a L ih => simp only [wcons,sum_contract,scaled,at_box,ih]

/-- The point equation transports all degrees simultaneously. -/
theorem count (h : Twice L) (v : Form d) (j : Nat) :
    weighted L (fun b => run v b j) = 2 * mass v j := by
  have e (x : Point d) := h x
  rw [← at_list]
  simp only [e,at_constant]

end Ternary.Tropicbird
