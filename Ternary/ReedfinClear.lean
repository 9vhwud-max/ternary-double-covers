import Ternary.ReedfinTerms

/-! A vanishing aggregate replaces local transport on that pair. -/
namespace Ternary.Reedfin
open Cycle Lift
set_option maxHeartbeats 7430000
set_option maxRecDepth 7436

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total Flag Chart)
open Waterjay (coord MatrixAt)
open Marshjay (cut)
open Larkjay (put self other same twice swap)
open Greenjay (mulAll rest)
variable {d k : Nat}
open Lakejay
open Greenjay (two_factors)
open Pearlwing
open Firejay (Book Query level value quiet)
open Mistjay (charge)
open Tanglejay

theorem free {L : List (Box d)} (k : Nat) {i j : Fin d} (n : i≠j)
    (h : Vanishes L i j) (r : Flags d) (o : r i=none) (p : r j=none) :
    diff j (diff i (residue L k)) r=0 := by
  have a := each true r n o p h
  have b := each false r n o p h
  have c : diff j (diff i (baseCost d)) r=0 := by
    rw [baseCost,product _ _ n o p,rate_zero,Int.zero_mul,Int.zero_mul]
  have x := linear i j (prices L true) (prices L false) 1 1 r
  simp only [a,b,Int.one_mul,Int.add_zero] at x
  have y := linear i j (fun s => prices L true s+prices L false s) (baseCost d) 1 (-(2*(k : Int))) r
  simp only [x,c,Int.one_mul,Int.mul_zero,Int.add_zero,Int.neg_mul,←Int.sub_eq_add_neg] at y
  exact y

def Alternative (L : List (Box d)) := ∀ i j, i<j →
  MatrixAt (fun b => b∈L) i j ∨ Vanishes L i j

theorem freeze_pair {L : List (Box d)} (k : Nat) (a : Alternative L) (i j : Fin d)
    (n : i<j) (m : ¬MatrixAt (fun b => b∈L) i j) (r : Flags d)
    (o : r i=none) (p : r j=none) : diff j (diff i (residue L k)) r=0 :=
  free k (Fin.ne_of_lt n) ((a i j n).resolve_left m) r o p

end Ternary.Reedfin
