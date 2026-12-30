import Ternary.GreaterwingDiagonal

/-! The joint price summed over all ordered triples. -/
namespace Ternary.Greaterwing
open Lower Chart
set_option maxHeartbeats 6310000
set_option maxRecDepth 6316

open Plover Heron Pine Auk Eider Dotterel Flamingo Gallinule
open Blackcap Cassowary Dunnock Hoatzin
open Skua hiding fund
open Stiltfinch Dovelet Bricktail Tricolour Batbird

variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}
open Bobwhite

variable (P : Field L J)

theorem all_three (hi : i∈J) (hj : j∈J) (hk : k∈J) :
    3*P.sum (fun _ => fund) ≤ P.sum (fun w => cycle3 (payAt L w) i j k)+
      repeats i j k * (43845300*P.sum (halfAt L)) := by
  by_cases e : i=j ∨ i=k ∨ j=k
  · have hb := Nat.mul_le_mul_right (43845300*P.sum (halfAt L)) ((repetitions i j k).mpr e)
    have := one_bill P hi hj hk
    have := one_bill P hj hk hi
    have := one_bill P hk hi hj
    simp only [cycle3,P.add]
    omega
  have a := P.le (fun _ h => Bobwhite.distinct h hi hj hk (by grind) (by grind) (by grind))
  simp only [on_three,P.mul,P.shift k hk,P.shift j hj,P.shift i hi] at a
  omega

noncomputable def combined (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  tripleTotal J (payAt L v)

theorem integral :
    J.length^3*P.sum (fun _ => fund) ≤ P.sum (combined L J)+
      43845300*J.length^2*P.sum (halfAt L) := by
  have z := total_le J _ _ fun i hi => total_le J _ _ fun j hj =>
    total_le J _ _ fun k hk => all_three P hi hj hk
  have e : P.sum (fun w => tripleTotal J (cycle3 (payAt L w)))=3*P.sum (combined L J) := by
    simp only [cycles,P.mul]
    rfl
  have u : tripleTotal J repeats=3*J.length^2 := repeat_sum P.nodup
  simp only [tripleTotal,P.swap] at e
  unfold tripleTotal at u
  simp only [total_plus,total_const,scale_back] at z
  rw [e,u] at z
  grind

end Ternary.Greaterwing
