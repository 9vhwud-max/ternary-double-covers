import Ternary.TropicbirdSizes

/-! The integer quadratic bound on regular contributions. -/
namespace Ternary.Tropicbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

theorem absent (r : Point d) (b c : Box d) :
    (0 < matchesAt r c → layer r b c 0 = 0) ∧
    (1 < matchesAt r c → layer r b c 1 = 0) := by
  unfold layer matchesAt
  induction d with
  | zero => simp [Root.agreement]
  | succ d ih =>
    obtain ⟨u,v⟩ := ih r.2 b.2 c.2
    by_cases x : c.1 = .one r.1
    · simp only [Root.agreement,ite_true,band,run,x,head_empty,
        Nat.zero_mul,Nat.zero_add]
      refine ⟨fun _ => trivial,fun t => ?_⟩
      rw [u (by omega),Nat.mul_zero]
    · simp only [Root.agreement,ite_eq_right x,band,run]
      exact ⟨fun t => by rw [u t,Nat.mul_zero], fun t => by
        rw [u (by omega),v t,Nat.mul_zero,Nat.mul_zero,Nat.add_zero]⟩

/-- Multiplication by 1+z shifts the integer parameter by one. -/
theorem advance (m x y z : Nat) (h : 2*m*y ≤ 2*z + m*(m+1)*x) :
    2*(m+1)*(y+x) ≤ 2*(z+y) + (m+1)*(m+1+1)*x := by
  grind

theorem convex (h : matchesAt r c = 0) (b : Box d) (t : Nat) :
    2*t*layer r b c 1 ≤ 2*layer r b c 2 + t*(t+1)*layer r b c 0 := by
  unfold layer
  induction d generalizing t with
  | zero => simp [run]
  | succ d ih =>
    obtain ⟨e,g⟩ := rest_reg h
    have cap := ih g b.2
    let a := co (localBand r.1 b.1) c.1
    have push (x y z : Nat) (u : 2*t*y ≤ 2*z + t*(t+1)*x) :
        2*t*(a*y) ≤ 2*(a*z)+t*(t+1)*(a*x) := by
      have q := Nat.mul_le_mul_left a u
      grind
    simp only [band,run]
    rcases head_good r.1 b.1 c.1 e with l|l
    · simp only [l,Nat.zero_mul,Nat.add_zero]
      exact push _ _ _ (cap t)
    · simp only [l,← Nat.mul_add]
      cases t with
      | zero => simp
      | succ t => exact push _ _ _ (advance _ _ _ _ (cap t))

/-- Only occurrences with a single matching singleton can meet the first boundary. -/
def edge (r : Point d) (b c : Box d) :=
  if matchesAt r c = 1 then layer r b c 1 else 0

def grant (L : List (Item d)) (r : Point d) (b : Box d) :=
  weighted L (edge r b)

theorem convex_all (r : Point d) (b c : Box d) (t : Nat) :
    2*t*layer r b c 1 ≤
      2*layer r b c 2 + t*(t+1)*layer r b c 0 + 2*t*edge r b c := by
  unfold edge
  by_cases g : matchesAt r c = 0
  · exact Nat.le_trans (convex g b t) (Nat.le_add_right _ _)
  split
  · omega
  · rw [(absent r b c).2 (by omega)]; simp

end Ternary.Tropicbird
