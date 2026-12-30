import Ternary.WhiskerwingCoins

/-! A uniform budget in either transverse index. -/
namespace Ternary.Whiskerwing
open Lower Chart
set_option maxHeartbeats 5760000
set_option maxRecDepth 5766

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
variable {f : Weight d} {R : Nat}

theorem alternatives {a r s : Ink} (h : axis z k=some a)
    (r0 : r≠a) (s0 : s≠a) (e : r≠s) (f : Weight d) :
    alt k f z=f (child z k r)+f (child z k s) := by
  rw [alt,ite_eq_right (by simp [h]),trio,shuffled _ r0 s0 e]
  have he : child z k a=z := by rw [child,←h,put_back]
  rw [he]; omega

/-- This bound uses one actual family of requests at each of two letters. -/
theorem purse_cap (g : ∀ x, f x * degree L x ≤ R*d) (k : Fin d) (z : Window d) :
    sumI (fun i => purse L f i k z) ≤ 2*R*d := by
  unfold purse
  cases h : axis z k with
  | none => simp [alt,h,sumI_zero]
  | some a =>
    obtain ⟨r,s,p,q,e⟩ := other_two a
    simp only [alternatives h p q e,sumI_add,sumI_mul]
    have h1 := g (child z k r)
    have h2 := g (child z k s)
    unfold degree at h1 h2
    rw [Nat.mul_assoc]
    omega

end Ternary.Whiskerwing
