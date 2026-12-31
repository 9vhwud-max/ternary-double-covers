import Ternary.FirelarkReflection

/-! Integral reflection on one query. -/
namespace Ternary.Nightjay
open Cycle Lift
set_option maxHeartbeats 6960000
set_option maxRecDepth 6966

open Rustywing (Hue)
open Amberwing Dawnfinch Emberjay
variable {d k : Nat}
open Treejay
open Nightsun
open Firelark

def extra : Flag → Flag → Nat
  | none,none => 0
  | _,r => level r

def bonus : {n : Nat} → Chart n → Chart n → Nat
  | 0,_,_ => 1
  | _+1,A,r => extra A.1 r.1 * bonus A.2 r.2

theorem down_multiple (A r : Chart d) (b : Box d) :
    scale r ∣ product down A r b := by
  induction d with
  | zero => exact Nat.dvd_refl _
  | succ d ih =>
    rw [scale,product]
    exact Nat.mul_dvd_mul (multiple _ _ _) (ih _ _ _)

theorem down_zero (A r : Chart d) (b : Box d) :
    product up A r b=0 → product down A r b=0 := by
  induction d with
  | zero => intro h; cases h
  | succ d ih =>
    rw [product,product]
    intro e
    rcases Nat.mul_eq_zero.mp e with h|h
    · rw [support _ _ _ h,Nat.zero_mul]
    rw [ih _ _ _ h,Nat.mul_zero]

theorem quiet (A r : Chart d) :
    bonus A r=0 ∨ (bonus A r=scale r ∧ ∀ b, product up A r b=product down A r b) := by
  induction d with
  | zero => exact .inr ⟨rfl,fun _ => rfl⟩
  | succ d ih =>
    rw [bonus,scale]
    rcases ih A.2 r.2 with e|⟨e,u⟩
    · exact .inl (by rw [e,Nat.mul_zero])
    have j (a t : Flag) : extra a t=0 ∨
        (extra a t=level t ∧ ∀ s, up a t s=down a t s) := by
      cases a <;> cases t
      · exact .inl rfl
      all_goals exact .inr ⟨rfl,fun _ => rfl⟩
    rcases j A.1 r.1 with p|⟨p,w⟩
    · exact .inl (by rw [p,Nat.zero_mul])
    exact .inr ⟨by rw [e,p],fun b => by rw [product,product,u,w]⟩

end Ternary.Nightjay
