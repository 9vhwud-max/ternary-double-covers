import Ternary.RustywingWords

/-! Product tests on the ternary alphabet. -/
namespace Ternary.Rustywing
open Cycle Lift
set_option maxHeartbeats 6550000
set_option maxRecDepth 6556

variable {d : Nat}

def tri (f : Hue → Nat) := f 0 + f 1 + f 2

/-- Integrate a test on words using the same one-coordinate weights. -/
def integral (p : Hue → Nat) : Nat → (Pt → Nat) → Nat
  | 0, f => f []
  | d+1, f => tri fun i => p i * integral p d (fun x => f (i::x))

theorem const (p : Hue → Nat) {f : Pt → Nat} {t : Nat}
    (e : ∀ x, x.length=d → f x = t) : integral p d f = (tri p)^d*t := by
  induction d generalizing f with
  | zero => simpa [integral] using e [] rfl
  | succ d ih =>
    have a : ∀ i, integral p d (fun x => f (i::x)) = (tri p)^d*t :=
      fun i => ih (fun x h => e (i::x) (by simp [h]))
    rw [integral,Nat.pow_succ]
    simp only [tri,a]
    grind

theorem add (p : Hue → Nat) (f g : Pt → Nat) :
    integral p d (fun x => f x + g x) = integral p d f + integral p d g := by
  induction d generalizing f g with
  | zero => rfl
  | succ d ih =>
    simp only [integral,tri,ih,Nat.mul_add]
    omega

theorem factor (p : Hue → Nat) (t : Nat) (f : Pt → Nat) :
    integral p d (fun x => t * f x) = t*integral p d f := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    simp only [integral,tri,ih]
    grind

def product (p : Hue → Nat) : Tile → Nat
  | [] => 1
  | s::b => tri (fun i => p i * s.hit i) * product p b

theorem on_box (p : Hue → Nat) (b : Tile) :
    integral p b.length (inc b) = product p b := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    simp only [List.length_cons,integral,tri,inc,factor,ih,product]
    grind

end Ternary.Rustywing
