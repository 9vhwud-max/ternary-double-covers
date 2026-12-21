import Ternary.BeaconCutTree
import Ternary.AuroraCut

/-! Direct visibility test and comparison to the one-axis bound. -/
namespace Ternary.BeaconCut
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Chart Lower SupportCode AuroraDense
open scoped Classical
variable {n d : Nat}


variable {L : List (Box (n+1))}

def refined (L : List (Box (n+1))) (i : Fin (n+1)) (a : Fin 3) :=
  tariff (prescribed L i a)

theorem refined_bounds (h : Double L) (i : Fin (n+1)) (a : Fin 3) :
    floorCost L i a ≤ refined L i a ∧ refined L i a ≤ (bin L i (.omitOne a)).length := by
  have e (y) : prescribed L i a y % 2 = prescribed L i a y := by
    unfold prescribed;omega
  constructor
  · have b := tariff_mass (prescribed L i a)
    simp only [e] at b
    change census 1 1 (prescribed L i a) ≤ 2^n * tariff (prescribed L i a) at b
    unfold floorCost refined
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)).mpr
    rw [Nat.mul_comm _ (2^n),Nat.mul_succ]
    have := Nat.two_pow_pos n;omega
  · exact tariff_le _ _ (fun y => by rw [e,invisible h])

theorem comparison (h : Double L) (i : Fin (n+1)) :
    singles L i + sum3 (floorCost L i) ≤ singles L i + sum3 (refined L i) ∧
    singles L i + sum3 (refined L i) ≤ L.length := by
  have := refined_bounds h i 0;have := refined_bounds h i 1;have := refined_bounds h i 2
  have p := bin_sum L i
  simp only [sum3] at p ⊢
  omega

theorem dense (h : Double L) (w : Five L) (i : Fin (n+1)) (a : Fin 3) :
    418*2^n/459 + 1 + singles L i + refined L i a ≤
      L.length + (bin L i (.one a)).length := by
  have t : 418*2^n/459+1 ≤ (restrictList L i a).length := by
    apply Nat.succ_le_of_lt
    rw [Nat.div_lt_iff_lt_mul (by decide : 0<459),Nat.mul_comm _ 459]
    exact AuroraT.ratio (restrict_double h i a) (inherit_five w i a)
  have := sibling_count L i a
  have := refined_bounds h i a
  omega

theorem dense_test (h : Double L) (w : Five L) (i : Fin (n+1)) (a : Fin 3)
    (low : 2^(n+1) + (bin L i (.one a)).length ≤
      418*2^n/459 + singles L i + refined L i a) : 2^(n+1) < L.length := by
  have := dense h w i a;omega

end Ternary.BeaconCut
