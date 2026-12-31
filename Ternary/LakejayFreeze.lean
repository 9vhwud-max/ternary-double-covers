import Ternary.OspreyjayDistinction

/-! Resolve a vanishing second difference by freezing an open coordinate. -/
namespace Ternary.Lakejay
open Cycle Lift
set_option maxHeartbeats 7400000
set_option maxRecDepth 7406

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total Flag Chart)
open Waterjay (coord MatrixAt)
open Marshjay (cut)
open Larkjay (put self other same twice swap)
open Greenjay (mulAll rest)
variable {d k : Nat}

abbrev Flags (n : Nat) := Fin n → Flag
abbrev Board (n : Nat) := Flags n → Int

def freeze (r : Flags d) (i : Fin d) (a : Hue) : Flags d := put r i (some a)

/-- Difference from the sum of the three frozen tests. -/
def diff (i : Fin d) (F : Board d) : Board d :=
  fun r => F r-total (fun a => F (freeze r i a))

def count : {n : Nat} → Flags n → Nat
  | 0,_ => 0
  | _+1,r => (if r 0=none then 1 else 0)+count (cut r)

theorem decrease (r : Flags d) (i : Fin d) (a : Hue) (o : r i=none) :
    count (freeze r i a)<count r := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero =>
      have l : cut (freeze r 0 a)=cut r := by
        funext j
        exact other r (some a) (Fin.succ_ne_zero j)
      have t : freeze r 0 a 0=some a := self _ _ _
      rw [count,t,count,o,l]
      simp
    | succ j =>
      have l : cut (freeze r j.succ a)=freeze (cut r) j a := by
        funext u
        simp [freeze,put,cut]
      have t : freeze r j.succ a 0=r 0 := other r (some a) (Ne.symm (Fin.succ_ne_zero j))
      rw [count,t,count,l]
      have J := ih (cut r) j o
      omega

theorem frozen_zero (F : Board d) (r : Flags d) (i j : Fin d) (n : i≠j)
    (p : r i=none) (q : r j=none) (z : diff j (diff i F) r=0)
    (ih : ∀ s, count s<count r → F s=0) : F r=0 := by
  have t (b : Hue) : diff i F (freeze r j b)=0 := by
    have v := decrease r j b q
    have w : freeze r j b i=none := (other r (some b) n).trans p
    have a (x : Hue) := ih _ (Nat.lt_trans (decrease _ i x w) v)
    simp only [diff,ih _ v,a,total,Int.add_zero,Int.sub_zero]
  have a (x : Hue) := ih _ (decrease r i x p)
  rw [diff] at z
  simp only [t,total,Int.add_zero,Int.sub_zero] at z
  simp only [diff,a,total,Int.add_zero,Int.sub_zero] at z
  exact z

end Ternary.Lakejay
