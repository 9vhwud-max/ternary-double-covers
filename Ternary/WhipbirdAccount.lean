import Ternary.StriatedfinchTail

/-! Rational exposure caps by blending two consecutive integral bounds. -/
namespace Ternary.Whipbird
open Lower Chart
set_option maxHeartbeats 4260000
set_option maxRecDepth 4266

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {i : Fin d} {v : Fin 3} {u : Cut}
open Skatebird Forktail Stoneturner Saltator
variable {s t : Side}
open Mangotree Turnstone Chart.Step
variable {r : Layout d}
open Crestedlark
variable {k : Nat}
variable {p q : Nat}
open Coppersmith
open Broadwing
open Striatedfinch Swamphen
variable {A B D : Nat}
def rateAt (k p q r : Nat) :=
  (p+q)*r + p*tail r k + q*tail r (k+1)

def debit (k p q : Nat) (b c : Box d) :=
  rateAt k p q (Saltator.depth b c)*headcount b c

def account (L : List (Box d)) (k p q : Nat) :=
  duos L (fun b c => debit k p q b c+debit k p q c b)

def cap (k p q : Nat) := p*k+q*(k+1)

theorem one_edge (b c : Box d) (k p q : Nat) :
    debit k p q b c+debit k p q c b=
    (p+q)*entropy b c+p*(spill k b c+spill k c b)+
      q*(spill (k+1) b c+spill (k+1) c b) := by
  simp only [debit,rateAt,spill_eq,entropy]
  grind

theorem balance (L : List (Box d)) (k p q : Nat) :
    account L k p q=(p+q)*duos L entropy+p*overflow L k+q*overflow L (k+1) := by
  unfold account overflow
  rw [Sittella.pairs_eq (fun b _ c _ => one_edge b c k p q),Crestedlark.add,
    Crestedlark.add,Mangotree.scale,Mangotree.scale,Mangotree.scale]

theorem weighted (h : Double L) (k p q : Nat) :
    (6*(p+q)+18*cap k p q)*4^d≤
      2^d*((3*(p+q)+8*cap k p q)*L.length+4*cap k p q*CometInd.edges L)+
        account L k p q := by
  have t := Nat.mul_le_mul_left p (capped h k)
  have s := Nat.mul_le_mul_left q (capped h (k+1))
  have v := Nat.mul_le_mul_left (cap k p q) (spare_budget h)
  rw [balance]
  unfold cap at *
  grind

end Ternary.Whipbird
