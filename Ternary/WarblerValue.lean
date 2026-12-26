import Ternary.WarblerTilt

/-! The exact exponential response and a bound for all other boxes. -/
namespace Ternary.Warbler
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

theorem boost_co (q n : Nat) (x : Fin 3) (s t : Side) (e : t ≠ .one x) :
    let g := localBand x s
    co (mix q n g) t =
      co g t * (if li g t = 0 then low q n else (q+1)^(2*n)) := by
  dsimp only
  rw [co_mix]
  split
  · rename_i p; rw [p,Nat.mul_zero,Nat.add_zero,Nat.mul_comm]
  · rename_i p
    have z := (head_good x s t e).resolve_left p
    rw [z,← Nat.add_mul,add_boost,Nat.mul_comm]

theorem exp_hit (q : Nat) (w : Nat → Nat) (h : matchesAt r c = 0) (b : Box d) :
    let H := score w r b c
    let W := total (axes r b) w
    value q w r b c * q^(2*H) = layer r b c 0 * q^(2*W) * (q+1)^(2*H) := by
  induction d with
  | zero => simp [value,run,layer,score,axes]
  | succ d ih =>
    obtain ⟨e,g⟩ := rest_reg h
    have u := ih g b.2
    dsimp only at u ⊢
    rw [score_step,width_sum]
    have z : value q w r b c =
        co (mix q (width w d r.1 b.1) (localBand r.1 b.1)) c.1 *
          value q w r.2 b.2 c.2 := rfl
    have y : layer r b c 0 = co (localBand r.1 b.1) c.1 * layer r.2 b.2 c.2 0 := rfl
    rw [z,y,boost_co _ _ _ _ _ e]
    split
    · simp only [low,Nat.zero_add,Nat.mul_add 2 (width _ _ _ _),Nat.pow_add]
      rw [Nat.mul_assoc _ (value _ _ _ _ _),u]
      grind
    · rename_i v
      have eq : b.1 = .omitOne r.1 := by
        by_cases t : b.1 = .omitOne r.1
        · exact t
        · exact False.elim (v (need_bridge _ _ _ t))
      simp only [width,ite_eq_left eq,Nat.mul_add,Nat.pow_add]
      have j := congrArg ((co (localBand r.1 b.1) c.1 * (q+1)^(2*w d) * q^(2*w d)) * ·) u
      grind

theorem lower_hit (q : Nat) (w : Nat → Nat) (r : Point d) (b c : Box d) :
    layer r b c 0 * q^(2*total (axes r b) w) * (q+1)^(2*score w r b c) ≤
      value q w r b c * q^(2*score w r b c) := by
  by_cases e : matchesAt r c = 0
  · exact Nat.le_of_eq (exp_hit q w e b).symm
  rw [(absent _ _ _).1 (Nat.pos_of_ne_zero e)]
  simp

end Ternary.Warbler
