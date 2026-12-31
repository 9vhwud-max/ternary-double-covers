import Ternary.PearlwingFactors

/-! Products and sums under two freezing differences. -/
namespace Ternary.Pearlwing
open Cycle Lift
set_option maxHeartbeats 7410000
set_option maxRecDepth 7416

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

theorem product (g : Grid d) (r : Flags d) {i j : Fin d} (n : i≠j)
    (u : r i=none) (v : r j=none) :
    diff j (diff i (cost g)) r=slope (g i)*slope (g j)*rest i j (factors g r) := by
  have t := first g r n u none
  rw [←v,same,v] at t
  rw [diff,t]
  simp only [freeze,first g r n u,total]
  unfold slope total
  simp only [Int.mul_sub,Int.mul_add,Int.sub_mul,Int.add_mul]

theorem sum {α : Type} (L : List α) (F : α → Board d) (i j : Fin d) (r : Flags d) :
    diff j (diff i (fun x => (L.map (fun a => F a x)).sum)) r =
      (L.map (fun a => diff j (diff i (F a)) r)).sum := by
  induction L with
  | nil => simp [diff,total]
  | cons a L ih =>
    rw [List.map_cons,List.sum_cons,←ih]
    simpa only [Int.one_mul,List.map_cons,List.sum_cons] using
      linear i j (F a) (fun x => (L.map (fun c => F c x)).sum) 1 1 r

end Ternary.Pearlwing
