import Ternary.RockfowlStrict

/-! Constant mark counts descend separately to singleton and pair tails. -/
namespace Ternary.Rockfowl
open Lower Chart
set_option maxHeartbeats 2580000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Active SupportCode
variable {d : Nat} {U : List (Box d)} {α : Type}

def flat (L : List α) (k : Nat) (b : α → Box d) (f : α → Nat) : Prop :=
  ∀ x, total L (fun u => f u * oddHit x (b u)) = k

theorem single_split (z : Cut) (x : Window d) (b : Box (d+1)) :
    oddHit (d:=d+1) (z,x) b = (overlap z b.1%2)*oddHit x b.2 := by
  unfold oddHit
  change (overlap z b.1 * vol x b.2)%2=_
  rw [Nat.mul_mod]
  rcases overlap_cases z b.1 with e|e|e <;> rw [e] <;> omega

theorem at_cut {L : List α} {k : Nat} {b : α → Box (d+1)} {f : α → Nat}
    (h : flat L k b f) (z : Cut) :
    flat L k (fun u => (b u).2) (fun u => f u * (overlap z (b u).1%2)) := by
  intro x
  have := h (z,x)
  simpa only [single_split,Nat.mul_assoc] using this

def unit (s : Side) := overlap none s%2

theorem unit_pair (s : Side) : unit s + isPair s = 1 := by
  cases s with | one i | omitOne i => revert i; decide

theorem at_head {L : List α} {k : Nat} {b : α → Box (d+1)} {f : α → Nat}
    (h : flat L k b f) :
    flat L k (fun u => (b u).2) (fun u => f u * isPair (b u).1) := by
  intro x
  have row (a : Side) :
      overlap none a%2+overlap (some 0) a%2+overlap (some 1) a%2+overlap (some 2) a%2=2 := by
    cases a with | one v | omitOne v => revert v;decide
  have q : total L (fun u => f u * oddHit x (b u).2)=2*k := by
    have add {a b c d : Nat} (m : a=b) (n : c=d) : a+c=b+d := by rw [m,n]
    have y := add (add (add (at_cut h none x) (at_cut h (some 0) x))
      (at_cut h (some 1) x)) (at_cut h (some 2) x)
    simp only [←total_plus,←Nat.add_mul,←Nat.mul_add,row] at y
    have move (a c : Nat) : a*2*c=2*(a*c) := by rw [Nat.mul_comm a 2,Nat.mul_assoc]
    simp only [move,total_scale] at y
    omega
  have p := at_cut h none x
  change total L (fun u => f u * unit (b u).1 * oddHit x (b u).2) = k at p
  have t : total L (fun u => f u * unit (b u).1 * oddHit x (b u).2) +
      total L (fun u => f u * isPair (b u).1 * oddHit x (b u).2) =
      total L (fun u => f u * oddHit x (b u).2) := by
    simp only [←total_plus,←Nat.add_mul,←Nat.mul_add,unit_pair,Nat.mul_one]
  change total L (fun u => f u * isPair (b u).1 * oddHit x (b u).2) = k
  omega

end Ternary.Rockfowl
