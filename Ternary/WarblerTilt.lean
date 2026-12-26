import Ternary.WarblerJoint

/-! A product probe with nonnegative local coefficients. -/
namespace Ternary.Warbler
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

/-- The weight of a non-root letter and the increment for a root letter. -/
def low (q n : Nat) := q^(2*n)
def boost (q n : Nat) := (q+1)^(2*n) - q^(2*n)
def mix (q n : Nat) (s : Entry) : Entry :=
  (fun i => low q n * s.1 i + boost q n * s.2 i,fun _ => 0)

def width (w : Nat → Nat) (i : Nat) (x : Fin 3) (s : Side) :=
  if s = .omitOne x then w i else 0

def tilt (q : Nat) (w : Nat → Nat) : {d : Nat} → Point d → Box d → Form d
  | 0,_,_ => ()
  | i+1,r,b =>
      (mix q (width w i r.1 b.1) (localBand r.1 b.1),tilt q w r.2 b.2)

def value (q : Nat) (w : Nat → Nat) (r : Point d) (b c : Box d) :=
  run (tilt q w r b) c 0

def norm (q : Nat) (w : Nat → Nat) (r : Point d) (b : Box d) :=
  Tropicbird.mass (tilt q w r b) 0

theorem add_boost (q n : Nat) :
    low q n + boost q n = (q+1)^(2*n) :=
  Nat.add_sub_of_le (Nat.pow_le_pow_left (Nat.le_succ _) _)

theorem co_mix (q n : Nat) (s : Entry) (t : Side) :
    co (mix q n s) t = low q n * co s t + boost q n * li s t := by
  simp only [mix,co,li,eval3]
  grind

theorem cc_mix (q n : Nat) (s : Entry) :
    cc (mix q n s) = low q n * cc s + boost q n * ll s := by
  simp only [mix,cc,ll,eval3]
  grind

theorem norm_step (q : Nat) (w : Nat → Nat) {r : Point (d+1)} {b : Box (d+1)}
    (e : b.1 ≠ .one r.1) :
    norm q w r b =
      (if b.1 = .omitOne r.1 then pairSum q (w d) else 1) * norm q w r.2 b.2 := by
  have p := size_entry r.1 b.1 e
  simp only [norm,tilt,Tropicbird.mass,cc_mix,width]
  split
  · rename_i g
    rw [ite_eq_left g] at p
    rw [p.1,p.2,Nat.mul_one,Nat.mul_two,Nat.add_assoc,add_boost]; rfl
  · rename_i g
    rw [ite_eq_right g] at p
    rw [p.1,p.2]; rfl

theorem width_sum (w : Nat → Nat) (r : Point (d+1)) (b : Box (d+1)) :
    total (axes r b) w = width w d r.1 b.1 + total (axes r.2 b.2) w := by
  rw [axes,width]; split <;> simp

end Ternary.Warbler
