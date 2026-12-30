import Ternary.SapayoaSlices

/-! Universal accounting at the top rank. -/
namespace Ternary.Sapayoa
open Lower Chart
set_option maxHeartbeats 5570000
set_option maxRecDepth 5576

open Meadowlark Copperbird
open Joint hiding row
variable {d : Nat} {A L : List (Box d)} {B : List (Box (d+1))}
open Xenicus

theorem degree_mass (L : List (Box d)) (k : Nat) :
    sumI (fun i => through L i k)=k*C L k := by
  simp only [through,C,sumI_swap,←total_scale]
  apply congrArg (total L)
  funext x
  by_cases e : pairs x=k
  · simp only [e,ite_true,sumI_pairs,Nat.mul_one]
  simp [e,sumI_zero]

theorem cut_axis_sum (B : List (Box (d+1))) (i : Fin (d+1)) :
    B.length+total B (fun x => isPair (axis x i))=width B i := by
  unfold width
  rw [total_plus,total_const]
  omega

theorem top_bills (B : List (Box (d+1))) (i : Fin (d+1)) :
    2*C B (d+1)≤sum3 (fun v => C (restrictList B i v) d) := by
  have h := across B i d
  rw [through_full] at h
  have := through_le B i d
  omega

theorem width_three (B : List (Box 3)) (i : Fin 3) :
    width B i=B.length+Xi B i+through B i 2+C B 3 := by
  have t : total B (fun x => isPair (axis x i))=Xi B i+through B i 2+through B i 3 := by
    simp only [Xi,through,←total_plus]
    apply congrArg (total B)
    funext x
    have := pairs_le x
    have p := pairs_shrink x i
    grind
  rw [show through B i 3=C B 3 from through_full B i] at t
  rw [← cut_axis_sum,t]
  simp only [Nat.add_assoc]

end Ternary.Sapayoa
