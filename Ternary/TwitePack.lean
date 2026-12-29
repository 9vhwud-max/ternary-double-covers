import Ternary.SeedeaterScore

/-! Discount density survives arbitrary powers and free padding. -/
namespace Ternary.Twite
open Lower Chart
set_option maxHeartbeats 3110000
set_option maxRecDepth 4096

open Greylag hiding size
open Rosella Piculet Seedeater
variable {m n k : Nat} {R : List (Row (Fin m))} {S : List (Row (Fin n))}
def Discount (a b : Nat) (R : List (Row (Fin m))) :=
  ∀ i : Fin m, (↑b : Int)*Piculet.score R [(i,none)]+↑a*↑R.length≤0

variable {a b : Nat}

theorem combine (p : Discount a b R) (q : Discount a b S) :
    Discount a b (product R S) := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    have t := Int.mul_le_mul_of_nonneg_right (p j) (Int.natCast_nonneg S.length)
    rw [price_left,size,Int.natCast_mul]
    rw [Int.add_mul,Int.mul_assoc,Int.mul_assoc,Int.zero_mul] at t
    exact t
  intro j
  have t := Int.mul_le_mul_of_nonneg_right (q j) (Int.natCast_nonneg R.length)
  rw [price_right,size,Int.natCast_mul,Int.mul_comm (↑R.length : Int),Int.mul_comm (↑R.length : Int)]
  rw [Int.add_mul,Int.mul_assoc,Int.mul_assoc,Int.zero_mul] at t
  exact t

theorem pad (h : a≤b) (n : Nat) : Discount a b [fun _ : Fin n => 2] := by
  intro i
  simp [Piculet.score,term,factor]
  omega

theorem pack (h : a≤b) (u : R.Pairwise Clash) (p : Discount a b R)
    (l : m*k≤n) :
    ∃ S : List (Row (Fin n)), S.Pairwise Clash ∧ S.length=R.length^k ∧ Discount a b S := by
  induction k generalizing n with
  | zero =>
    exact ⟨[fun _ => 2],by simp,by simp,pad h n⟩
  | succ k ih =>
    rw [Nat.mul_succ] at l
    obtain ⟨S,c,w,z⟩ := ih (n:=n-m) (by omega)
    have v : ∃ T : List (Row (Fin (m+(n-m)))),
        T.Pairwise Clash ∧ T.length=R.length^(k+1) ∧ Discount a b T := by
      refine ⟨product R S,Seedeater.clear u c,?_,combine p z⟩
      rw [size,w,Nat.pow_succ,Nat.mul_comm]
    rw [Nat.add_sub_of_le (show m≤n by omega)] at v
    exact v

end Ternary.Twite
