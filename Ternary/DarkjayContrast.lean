import Ternary.DarkjayCorners

/-! Synchronization identifies the mixed coefficients with opposite signs. -/
namespace Ternary.Darkjay
open Cycle Lift
set_option maxHeartbeats 7480000
set_option maxRecDepth 7486

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total)
open Waterjay (coord MatrixAt)
open Larkjay (put self other same twice swap)
open Greenjay (Weights values mulAll rest rest_eq)
open Reedfin (Tariff outside weight Vanishes)
open Tanglejay (Fair)
variable {d k : Nat}
open Scarletjay (Omits interpolate missing)
open Swiftjay (spot cell bucket amount coeff)

theorem sum_ledger {i j : Fin d} {a b x y : Hue} (m : x≠a) (n : y≠b)
    {L : List (Box d)} (l : Lock L i j a b) (z : Weights d) :
    (L.map (fun c => Inkbird.entry (square a b x y) (coord c i) (coord c j) *
      rest i j (values z c))).sum=coeff L i j a b z+coeff L i j x y z := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    have p := l c (by simp)
    have q := ih (fun t s => l t (List.mem_cons_of_mem _ s))
    rw [List.map_cons,List.sum_cons,q]
    simp only [coeff,bucket,List.map_cons,List.sum_cons,Inkbird.entry,seen m n p,
      amount,spot,Int.mul_add,Int.add_mul]
    by_cases h : (tag (coord c i),tag (coord c j))=(a,b) <;>
      by_cases e : (tag (coord c i),tag (coord c j))=(x,y) <;>
      simp only [h,e,Prod.mk.injEq,Ne.symm m,Ne.symm n,m,n,false_and,
        ite_false,ite_true,Int.mul_zero,Int.mul_one,Int.zero_mul] <;> omega

theorem contrast {L : List (Box d)} (h : ∀ t, tally L t=k)
    {i j : Fin d} (r : i≠j) {a b : Hue} (l : Lock L i j a b)
    {x y : Hue} (m : x≠a) (n : y≠b) (z : Weights d) :
    coeff L i j a b z+coeff L i j x y z=0 :=
  (sum_ledger m n l z).symm.trans (Inkbird.cancel L h z r _ (centered a b x y))

end Ternary.Darkjay
