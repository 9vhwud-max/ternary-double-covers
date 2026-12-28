import Ternary.RockfowlPrices

/-! A nonempty ordinary list at six axes has exact minimum cost 65. -/
namespace Ternary.Rockfowl
open Lower Chart
set_option maxHeartbeats 2580000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 6)}

theorem strict_price (h : Mixed A U) :
    6651720+41310*C A 0+22960*C A 1+8908*C A 2+1740*C A 3+
      144*C A 4+180*C U 1+4032*C U 4 ≤ 103680*(A.length+U.length+C U 6) := by
  have a := Nat.mul_le_mul_left 1620 (Nat.le_of_eq (Aracari.mass6 h).symm)
  have b := Nat.mul_le_mul_left 100 (deep6 h)
  have c := Nat.mul_le_mul_left 405 (Aracari.tri6 h)
  have d := Nat.mul_le_mul_left 210 (short6 h)
  have e := Nat.mul_le_mul_left 12 (bill6 h)
  have u := Nat.add_le_add (Nat.add_le_add a b)
    (Nat.add_le_add c (Nat.add_le_add d e))
  clear a b c d e
  rw [Aracari.size6 A,Aracari.size6 U]
  omega

theorem level64 (h : Mixed A U) (n : A.length+U.length≤64) :
    A.length=0 ∧ U.length=64 ∧ C U 6=1 := by
  have p := strict_price h
  have z : C U 6≠0 := by omega
  have q := Aracari.negative h
  obtain ⟨a,u⟩ := Aracari.full6 h n z
  omega

theorem strict6 (h : Mixed A U) (a : A≠[]) :
    65≤A.length+U.length := by
  have := level64 h
  have z : A.length≠0 := fun k => a (List.length_eq_zero_iff.mp k)
  omega

theorem attained6 :
    ∃ S M : List (Box 6), Mixed S M ∧ S.length=12 ∧ S.length+M.length=65 :=
  attained 6 (by decide)

end Ternary.Rockfowl
