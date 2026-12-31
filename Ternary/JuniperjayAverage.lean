import Ternary.ReedjaySample

/-! Sum the mirror inequality over the five slot records. -/
namespace Ternary.Juniperjay
open Cycle Lift
set_option maxHeartbeats 7080000
set_option maxRecDepth 7086

open Rustywing (Hue)
open Marshjay
variable {d : Nat}
open Larkjay
open Fernjay
open Rainjay
open Reedjay
variable {k : Nat}

theorem at_point (f : Bits d → Nat) (x : Bits d) : f x≤area f := by
  induction d with
  | zero =>
    have e : x=(fun _ => false) := funext fun i => Fin.elim0 i
    rw [e,area]
    exact Nat.le_refl _
  | succ d ih =>
    have h := ih (fun y => f (grow (x 0) y)) (cut x)
    rw [restore] at h
    rw [area]
    cases v : x 0
    · rw [v] at h; exact Nat.le_trans h (Nat.le_add_right _ _)
    · rw [v] at h; exact Nat.le_trans h (Nat.le_add_left _ _)

theorem strengthened (E a : Bits d) (f : Bits d → Nat) (z : Flat E f) :
    area (fun x => f (erase E (shift a x)))+f E ≤ 2*area f := by
  rw [translate a (fun x => f (erase E x))]
  have h := at_point (fun x => f (shift E (erase E x))) (fun _ => false)
  have p : shift E (erase E (fun _ => false))=E := by
    funext i
    cases k : E i <;> simp [shift,erase,k]
  rw [p] at h
  have m : area f+area f=area (fun x => f (erase E x))+
      area (fun x => f (shift E (erase E x))) := by
    have q := congrArg (area (n:=d)) (funext (mirror E f z))
    rw [Marshjay.add,Marshjay.add,translate] at q
    exact q
  omega

theorem one (e w : Colors d) (f : Bits d → Nat) (z : Flat (special e w) f) :
    area (fun x => f (observe w (sample e x))) + f (observe w e) ≤ 2*area f := by
  simp only [read_sample]
  have p : observe w e=special e w := by
    funext i
    simp [observe,special,eq_comm]
  rw [p]
  exact strengthened _ _ _ z

theorem all (W : Labels d) (g : Ledger d) (h : Covers W g k) (e : Colors d) :
    five (fun t => area (fun x => g t (observe (W t) (sample e x))))=2^d*k := by
  rw [←sum5 (fun t x => g t (observe (W t) (sample e x)))]
  have p : (fun x => five (fun t => g t (observe (W t) (sample e x)))) =
      fun _ => k := funext fun x => h (sample e x)
  rw [p,Marshjay.const]

theorem flat (W : Labels d) (g : Ledger d) (h : Covers W g k) (e : Colors d)
    (z : ∀ t, Flat (special e (W t)) (g t)) : 2^d*k+k≤2*cost g := by
  rw [←all W g h e,cost,←factor5]
  have s (f u : Slot → Nat) : five f+five u=five (fun t => f t+u t) := by
    simp only [five]
    omega
  rw [←h e,s]
  exact five_le _ _ fun t => one e (W t) _ (z t)

end Ternary.Juniperjay
