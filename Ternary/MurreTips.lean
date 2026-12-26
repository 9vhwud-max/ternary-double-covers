import Ternary.LapwingLight

/-! Endpoint indicators and the odd and even matching problems. -/
namespace Ternary.Murre
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Lapwing
open scoped Classical
variable {d k m : Nat} {α : Type}

def site : {d : Nat} → Point d → Box d
  | 0,_ => ()
  | _+1,p => (Side.one p.1,site p.2)

def pin (p x : Point d) := hit (site p) x

theorem narrow (p : Point d) : pairs (site p) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih p.2

theorem here (p : Point d) : pin p p = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (Side.one p.1).hit p.1 * pin p.2 p.2 = 1
    simp [Side.hit,ih]

theorem absent (p x : Point d) (e : x ≠ p) : pin p x = 0 := by
  induction d with
  | zero => exact False.elim (e rfl)
  | succ d ih =>
    change (Side.one p.1).hit x.1 * pin p.2 x.2 = 0
    by_cases j : x.1 = p.1
    · have k : x.2 ≠ p.2 := by
        intro a
        apply e
        exact Prod.ext j a
      rw [ih p.2 x.2 k,Nat.mul_zero]
    · simp [Side.hit,j]

theorem pin_cases (p x : Point d) : pin p x = 0 ∨ pin p x = 1 := by
  by_cases h : x = p
  · subst x; exact Or.inr (here p)
  · exact Or.inl (absent _ _ h)

theorem hit_cases (b : Box d) (x : Point d) : hit b x = 0 ∨ hit b x = 1 := by
  induction d with
  | zero => exact Or.inr rfl
  | succ d ih =>
    have l : b.1.hit x.1 = 0 ∨ b.1.hit x.1 = 1 := by
      cases b.1 <;> simp [Side.hit] <;> omega
    rw [hit]
    rcases ih b.2 x.2 with z|z <;> simp [z,l]

def blank : (d : Nat) → Point d
  | 0 => ()
  | d+1 => (0,blank d)

abbrev Rod (b : Box d) := pairs b = 1 ∧
  ∃ p q : Point d, ∀ x, hit b x = pin p x + pin q x

def Dims (L : List (Box d)) := ∀ b ∈ L, Rod b

def Match (f g : Point d → Nat) :=
  ∃ L : List (Box d), Dims L ∧ ∀ x, tally L x + g x = f x

def Valid (f : Point d → Nat) := ∀ x, f x = 1 ∨ f x = 2

def weight (f : Point d → Nat) := total (grid d) f

def OpenAt (f : Point d → Nat) :=
  ∀ p, Match f (fun x => weight f % 2 * pin p x)

end Ternary.Murre
