import Ternary.NunbirdLow

/-! Seven-coin ledgers must be tight on a specified level. -/
namespace Ternary.Nunbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow
variable {P : List (Box 3)} {V : List (List (Box 3))}
open Fruitcrow
variable {s : Pattern d}

theorem numbers {a l r q : Nat}
    (x : 1≤a) (y : 9≤3*a+2*l) (z : 27≤3*a+4*l+6*r)
    (t : 27≤a+2*l+6*r+18*q) (n : a+l+r+q≤7) :
    (a=1 ∧ l=3 ∧ r=2 ∧ q=1) ∨ (a=3 ∧ l=0 ∧ r=3 ∧ q=1) ∨
    (a=3 ∧ l=0 ∧ r=4 ∧ q=0) := by
  have e : a≤2 → 3≤l := by
    intro h
    by_cases i : a=1
    · omega
    have j : a=2 := by omega
    have k : 2≤l := by omega
    by_cases u : q=0 <;> omega
  have v := Fruitcrow.coarse x e z t n
  rcases v with ⟨u,w,b⟩|u
  · right;omega
  exact .inl u

theorem obstruction {f : Signal 3} {n : Nat} {b : Prop} (k : Ledger f n b)
    (h : ∀ w, 1≤f w) : 7≤n ∧ (b → 8≤n) := by
  by_cases a : 8≤n
  · exact ⟨by omega,fun _ => a⟩
  obtain ⟨p,l,r,q,v,e,s,j,t,u⟩ := k
  have g (z : Pattern 3) : sizeAt z≤sumAt z f := by
    have w := sum_mono z (f:=fun _ => 1) h
    rwa [sum_unit,Nat.mul_one] at w
  have x : 1≤zeroes f := g t0
  have y : 9≤ones f := Nat.add_le_add (Nat.add_le_add (g t1) (g t2)) (g t3)
  have z : 27≤twos f := Nat.add_le_add (Nat.add_le_add (g t4) (g t5)) (g t6)
  have m : 27≤threes f := g t7
  have w := numbers (Nat.le_trans x e) (Nat.le_trans y s) (Nat.le_trans z j)
    (Nat.le_trans m t) (Nat.le_trans v (by omega))
  exact ⟨by omega,fun c => by have := u c;omega⟩

end Ternary.Nunbird
