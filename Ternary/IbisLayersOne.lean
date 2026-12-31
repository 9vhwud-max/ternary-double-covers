import Ternary.IbisJointOdd

/-! Deficient rank allows at most one full layer. -/
namespace Ternary.IbisLayers
open Cycle Lift
set_option maxHeartbeats 10960000
set_option maxRecDepth 10966

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open TraceShell (grow)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3} {t : Fin n}
variable {A B C D : List (Pt n)} {F G X Y Z : Pt n → Bool}
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
variable {P : Set (n+1)}
open IbisLift (part)
open IbisPrice (full)
open IbisThree (trace spread)
open IbisSlice (comp)
open IbisWide (E O wt)
open IbisSettle (Win read oddStars)
open IbisWindow (windows)
open IbisNonzero (Live)
open IbisLimit (Prices)
theorem high (P : Set (n+1))
    (h : rank (part P 0)=2^n ∨ rank (part P 1)=2^n ∨ rank (part P 2)=2^n) :
    2^n*rank (part P 0)+2^n*rank (part P 1)+2^n*rank (part P 2)+2^n*2^n
      ≤2^(n+1)*rank P := by
  have e : rank (spread P)=2^n := by
    apply Nat.le_antisymm (IbisPrice.cap _)
    unfold spread
    rcases h with t|t|t
    · rw [←t]; exact Nat.le_trans (IbisOrder.left _ _) (IbisOrder.left _ _)
    · rw [←t]; exact Nat.le_trans (IbisOrder.right _ _) (IbisOrder.left _ _)
    rw [←t]; exact IbisOrder.right _ _
  have m := Nat.mul_le_mul_left (2^n) (IbisThree.spreadPrice P)
  rw [e,Nat.mul_add,Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.pow_succ] at m
  exact m

theorem short (v : rank P<2^(n+1))
    (h : part P 0=full n ∨ part P 1=full n ∨ part P 2=full n) :
    (part P 0=full n ∧ part P 1≠full n ∧ part P 2≠full n) ∨
    (part P 1=full n ∧ part P 0≠full n ∧ part P 2≠full n) ∨
    (part P 2=full n ∧ part P 0≠full n ∧ part P 1≠full n) := by
  obtain ⟨a,b,c⟩ := IbisThree.pairs P
  rw [Nat.pow_succ] at v
  have t := IbisPrice.whole n
  rcases h with q|q|q
  · exact Or.inl ⟨q,fun e => by rw [q,e] at a; omega,fun e => by rw [q,e] at b; omega⟩
  · exact Or.inr (Or.inl ⟨q,fun e => by rw [q,e] at a; omega,fun e => by rw [q,e] at c; omega⟩)
  exact Or.inr (Or.inr ⟨q,fun e => by rw [q,e] at b; omega,fun e => by rw [q,e] at c; omega⟩)

end Ternary.IbisLayers
