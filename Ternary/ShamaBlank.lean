import Ternary.SunlarkNine

/-! Aggregating the three line demands on unused axes. -/
namespace Ternary.Shama
open Lower Chart
set_option maxHeartbeats 5680000
set_option maxRecDepth 5686

open Meadowlark Copperbird
open Joint hiding row
open Xenicus Sapayoa
variable {d : Nat} {B : List (Box (d+2))}

theorem no_unit {L : List (Box (d+1))} (h : StarLit L) (a : C L 0=0)
    (i : Fin (d+1)) : Xi L i≠1 := by
  intro e
  have t := Slimbill.odd_axis h a (i:=i) (by omega) 0
  have v := point_even (letters h i 0)
  have u := one_cut L i 0
  omega

theorem blank (h : StarLit B) (a : C B 0=0)
    {i : Fin (d+2)} (z : Xi B i=0) :
    9≤C B 1+2*through B i 2 := by
  have f (v) : 3≤C (restrictList B i v) 1 := by
    have u := one_cut B i v
    exact line_floor (letters h i v) (by omega)
  have t : sum3 (fun v => C (restrictList B i v) 1)+Xi B i=C B 1+2*through B i 2 :=
    across B i 1
  rw [sum3] at t
  have := f 0
  have := f 1
  have := f 2
  omega

theorem pair_bill (h : StarLit B) (a : C B 0=0)
    (p : Nat) (b : C B 1+2*p≤10) :
    (d+2)*(2*p)≤4*C B 2+p*C B 1 := by
  have f (i) : 2*p≤2*through B i 2+p*Xi B i := by
    have e := no_unit h a i
    by_cases z : Xi B i=0
    · have := blank h a z
      omega
    have u := Nat.mul_le_mul_left p (by omega : 2≤Xi B i)
    rw [Nat.mul_comm p 2] at u
    omega
  have s := sumI_mono f
  rw [uniform_sum,sumI_add,sumI_mul,sumI_mul,degree_mass,sum_Xi] at s
  omega

end Ternary.Shama
