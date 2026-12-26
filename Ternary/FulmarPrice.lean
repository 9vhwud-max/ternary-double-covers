import Ternary.TiliaBridge
import Ternary.DawnMix

/-! Alternating quadratic prices for the active windows of a head. -/
namespace Ternary.Fulmar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore
variable {j d : Nat} {L : List (Box j)} {c : Window j}

/-- A star is the full three-letter test. -/
def stars : {j : Nat} → Window j → Nat
  | 0, _ => 0
  | _+1, c => if c.1=none then stars c.2 + 1 else stars c.2

/-- The correction alternates sign. We price points at 72 and lines at 56. -/
def wave (k : Nat) : Int := 72+(-1)^k*(17*(k:Int)-(k:Int)^2)
def price (k : Nat) : Nat := (wave k).toNat

theorem price_cast {k : Nat} (hk : k≤21) : (price k : Int) = wave k := by
  have ht : ∀ i : Fin 22, 0 ≤ wave i.val := by decide
  exact Int.toNat_of_nonneg (ht ⟨k,by omega⟩)

theorem price0 : price 0=72 := by decide
theorem price1 : price 1=56 := by decide

/-- A third binomial average removes the quadratic term. -/
theorem three {k : Nat} (hk : k+3≤21) :
    price k + 3*price (k+1) + 3*price (k+2) + price (k+3) = 576 := by
  have e : ∀ i : Fin 19, price i.val + 3*price (i.val+1) +
      3*price (i.val+2) + price (i.val+3) = 576 := by decide
  exact e ⟨k,by omega⟩

def avg : Nat → Nat → Nat
  | 0, k => price k
  | n+1, k => avg n k + avg n (k+1)

theorem avg_three {n k : Nat} (h : k+n+3≤21) :
    avg (n+3) k = 72*2^(n+3) := by
  induction n generalizing k with
  | zero =>
    have := three (k:=k) (by omega)
    simp only [avg,show k+1+1=k+2 by omega,show k+2+1=k+3 by omega]
    omega
  | succ n ih =>
    rw [avg,ih (k:=k) (by omega),ih (k:=k+1) (by omega),Nat.pow_succ _ (n+3)]
    omega

theorem avg_bound {n : Nat} (h : n≤21) : avg n 0 ≤ 72*2^n := by
  by_cases e : n<3
  · exact (by decide : ∀ i : Fin 3, avg i.val 0 ≤ 72*2^i.val) ⟨n,e⟩
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show 3≤n by omega)
  rw [Nat.add_comm 3 v,avg_three (by omega)]
  exact Nat.le_refl _

end Ternary.Fulmar
