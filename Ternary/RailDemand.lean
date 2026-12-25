import Ternary.RailBank

/-! Three-coordinate gaps and the two-unit demand. -/
namespace Ternary.Rail
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

def sources (L : List (Box d)) (i j k l : Fin d) :=
  count L i j l + count L i k l + count L j k l

def price (n h : Nat) := if n=0 then 2*on h else Godwit.bill h

def ticket (L : List (Box d)) (i j k l : Fin d) :=
  price (sources L i j k l) (ink L (late i j k l) i j k)

def basis (L : List (Box d)) (i j k l : Fin d) :=
  oldPrice (Xi L l) (Xij L i l) (Xij L j l) (Xij L k l)+4*on (sources L i j k l)

theorem fee_small {n h : Nat} (p : price n h≤1) : h≤4*on n+7*price n h := by
  by_cases e : n=0
  · simp only [e,price,ite_true,on] at p ⊢
    split at p <;> omega
  have z : on n=1 := by unfold on; split <;> omega
  rw [z]
  unfold price Godwit.bill at p ⊢
  rw [ite_eq_right e] at p ⊢
  split at p <;> split <;> first | omega | grind

theorem small_cost (H : Soft L) (a : Four i j k l) (p : ticket L i j k l≤1) :
    mass (pay L i j k l) ≤ basis L i j k l + 7*ticket L i j k l := by
  unfold ticket at p ⊢
  unfold basis
  rw [split_pay]
  have := old_bound H a
  have := fee_small p
  omega

def lowCost (L : List (Box d)) (i j k : Fin d) :=
  C L 0+2*Xi L i+2*Xi L j+2*Xi L k+
    4*Xij L i j+4*Xij L i k+4*Xij L j k+8*count L i j k

variable {r s : Fin d}

theorem need (h : Double L) (E : Early L) (H : Soft L) (D : Grid i j k l r s)
    (p : lowCost L i j k+2*(basis L i j k l+basis L i j k r+basis L i j k s)≤38) :
    2 ≤ ticket L i j k l+ticket L i j k r+ticket L i j k s := by
  have t := E.collect h D
  rw [positions L D.front.three] at t
  apply Nat.le_of_not_lt; intro bad
  have := small_cost H D.front (by omega)
  have := small_cost H D.middle (by omega)
  have := small_cost H D.back (by omega)
  unfold lowCost at p; omega

theorem ticket12 (L : List (Box d)) (i j k l : Fin d) :
    ticket L i j k l=ticket L j i k l := by
  have p : late i j k l=late j i k l := by
    funext b; unfold late strand residual width; rw [Nat.add_comm (wide b i)]
  unfold ticket sources count; rw [cube12 i j l,p,ink_swap]
  rw [Nat.add_right_comm]

theorem ticket23 (L : List (Box d)) (i j k l : Fin d) :
    ticket L i j k l=ticket L i k j l := by
  have p : late i j k l=late i k j l := by
    funext b; unfold late strand residual width; rw [Nat.add_right_comm (wide b i)]
  unfold ticket sources count; rw [cube12 j k l,p,ink_flip]
  rw [Nat.add_comm (total L (cube i j l))]

end Ternary.Rail
