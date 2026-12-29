import Ternary.AntpittaCascade

/-! Charging only the last nodes above the cutoff, even when the debt rises again. -/
namespace Ternary.Antpitta
open Lower Chart
set_option maxHeartbeats 3450000
set_option maxRecDepth 4096

variable {a b c d e f g h k m n r t x y z : Nat}
theorem active (t : Ticket a g n) (h : a<g) : 0<n := by
  have z := one t
  by_cases v : n=0
  · have := z (by omega)
    rw [v,Nat.mul_zero] at this
    omega
  omega

theorem cover (t : Ticket a g n) (s : n≤m) : Ticket a g m := by
  rcases t with v|v
  · exact Or.inl v
  exact Or.inr (Nat.le_trans v (Nat.mul_le_mul_left _ s))

def tally (a g s : Nat) := if s=0 ∧ a<g then 1 else s

theorem count {l : Nat} (wa : Ticket a b k) (wb : Ticket a c l)
    (wc : Ticket a d m) (wd : Ticket a e n) (t : 2*g≤b+c+d+e) :
    Ticket a g (tally a g (k+l+m+n)) := by
  by_cases h : 2*a<g
  · apply cover (cascade wa wb wc wd t h)
    unfold tally
    split <;> omega
  by_cases p : a<g
  · apply cover (terminal a g (by omega))
    unfold tally
    split <;> omega
  exact Or.inl (by omega)

/-- At a last stop, no child can have a gap above the cutoff. -/
theorem stop {l : Nat} (wa : Ticket a b k) (wb : Ticket a c l)
    (wc : Ticket a d m) (wd : Ticket a e n) (t : 2*g≤b+c+d+e)
    (h : k+l+m+n=0) : g≤2*a ∧ (a=1 → a<g → g=2 ∧ b=1 ∧ c=1 ∧ d=1 ∧ e=1) := by
  have s : b≤a := Nat.le_of_not_lt (fun w => by have := active wa w;omega)
  have u : c≤a := Nat.le_of_not_lt (fun w => by have := active wb w;omega)
  have v : d≤a := Nat.le_of_not_lt (fun w => by have := active wc w;omega)
  have y : e≤a := Nat.le_of_not_lt (fun w => by have := active wd w;omega)
  omega

end Ternary.Antpitta
