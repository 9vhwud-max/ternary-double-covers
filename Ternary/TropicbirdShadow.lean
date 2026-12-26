import Ternary.TropicbirdAccount

/-! Opening the singleton coordinate of a contributor. -/
namespace Ternary.Tropicbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

/-- On a matching singleton open both non-root letters. Else intersect
the given side with the two non-root letters. -/
def openSide (x : Fin 3) (s : Side) : Entry :=
  (fun y => if y=x then 0 else if s = .one x then 1 else s.hit y,
   fun _ => 0)

def shadow : {d : Nat} → Point d → Box d → Form d
  | 0,_,_ => ()
  | _+1,r,c => (openSide r.1 c.1,shadow r.2 c.2)

theorem open_size (x : Fin 3) (s : Side) :
    cc (openSide x s) =
      (if s = .one x then 2 else 1) * (if s = .omitOne x then 2 else 1) := by
  cases s <;> rename_i y <;> revert y x <;> decide

theorem open_zero (x : Fin 3) (s t : Side) (n : t ≠ .one x) :
    co (openSide x t) s = co (localBand x s) t := by
  cases s <;> cases t <;> rename_i y z <;> revert n <;> revert y z x <;> decide

theorem open_one (x : Fin 3) (s : Side) :
    2 * li (localBand x s) (.one x) ≤ co (openSide x (.one x)) s := by
  cases s <;> rename_i y <;> revert y x <;> decide

theorem shadow_size (r : Point d) (c : Box d) :
    mass (shadow r c) 0 = 2^(matchesAt r c) * 2^(bridges r c) := by
  unfold matchesAt
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [shadow,mass,open_size,ih,Root.agreement,bridges]
    by_cases e : c.1 = .one r.1 <;> by_cases v : c.1 = .omitOne r.1 <;>
      simp only [e,v,ite_false,ite_true,Nat.pow_succ] <;> grind

theorem shadow_zero (h : matchesAt r c = 0) (b : Box d) :
    run (shadow r c) b 0 = layer r b c 0 := by
  unfold layer
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨e,g⟩ := rest_reg h
    simp only [shadow,band,run,open_zero _ _ _ e,ih g]

theorem shadow_one (h : matchesAt r c = 1) (b : Box d) :
    2 * layer r b c 1 ≤ run (shadow r c) b 0 := by
  induction d with
  | zero => contradiction
  | succ d ih =>
    change Root.agreement r c = 1 at h
    rw [Root.agreement] at h
    by_cases e : c.1 = .one r.1
    · rw [ite_eq_left e] at h
      have z : matchesAt r.2 c.2 = 0 := Nat.succ.inj h
      simp only [shadow,band,run,layer,e,head_empty,Nat.zero_mul,Nat.zero_add,
        ← Nat.mul_assoc,shadow_zero z]
      exact Nat.mul_le_mul_right _ (open_one _ _)
    · rw [ite_eq_right e] at h
      have z := (absent r.2 b.2 c.2).1 (show 0 < Root.agreement r.2 c.2 by omega)
      unfold layer at z ⊢
      simp only [shadow,band,run,open_zero _ _ _ e,z,Nat.mul_zero,Nat.add_zero]
      rw [Nat.mul_left_comm 2]
      exact Nat.mul_le_mul_left _ (ih h b.2)

end Ternary.Tropicbird
