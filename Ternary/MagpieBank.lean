import Ternary.MagpieGlobal

/-! Trade the ordered (1,2) offsets against the degree of heavy neighbours. -/
namespace Ternary.Magpie
open Lower Chart
set_option maxHeartbeats 930000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis
variable {f : Fin d → Fin d}

open Wagtail

def pivot (L : List (Box d)) (s i : Fin d) :=
  2*degree L four i*(degree L heavy i-1)+2*base s i*degree L heavy i

def mark (L : List (Box d)) (i : Fin d) := 2*degree L unit i*degree L four i

def keep (L : List (Box d)) (s : Fin d) := if degree L unit s=0 then 1 else 0

theorem tall (L : List (Box d)) (i : Fin d) :
    degree L heavy i=degree L tri i+degree L four i+degree L five i := by
  rw [split_heavy,split_high,Nat.add_assoc]

theorem row_balance {Z G T H U B V X : Nat} (w : H=T+G+V)
    (e : X+2*G=B*H+2*U*G+2*T*(G+V)+2*G*(G+V)) :
    B*(H+2*Z)+2*U*G+(2*G*(H-1)+2*Z*H)≤X+2*(B+H)*Z := by
  have h : 2*G*(H-1)+2*G=2*G*H := by
    by_cases p : H=0
    · have : G=0 := by omega
      simp [this]
    rw [←Nat.mul_succ,show (H-1).succ=H by omega]
  have g : 2*T*(G+V)+2*G*(G+V)=2*G*H+2*T*V := by rw [w]; grind
  have q : B*(H+2*Z)+2*Z*H=B*H+2*(B+H)*Z := by grind
  omega

theorem base_fee (H : Hub L s o) (F : Routing L s f)
    (y : degree L unit s≤2 ∨ degree L two s=0) (i : Fin d) :
    slice (credit L) i+keep L s*degree L two i ≤
      degree L two i*(degree L heavy i+2*base s i) := by
  rw [credit_all,←Nat.add_mul,Nat.mul_comm _ (degree L two i)]
  by_cases e : i=s
  · subst i
    rcases y with h|h
    · apply Nat.mul_le_mul_left
      rw [base,ite_eq_left rfl,keep]
      split <;> omega
    · simp [h]
  apply Nat.mul_le_mul_left
  have h := lines H F i
  have x : degree L unit i≤1 := by rw [unit_count H e,unit]; split <;> decide
  have t := sumI_ge (degree L unit) i
  change degree L unit i ≤ mass L unit at t
  rw [unit_mass H] at t
  unfold keep; split <;> omega

theorem bank (H : Hub L s o) (F : Routing L s f)
    (y : degree L unit s≤2 ∨ degree L two s=0) :
    sumT (credit L)+keep L s*mass L two+sumI (mark L)+sumI (pivot L s) ≤
      sumT (due L)+2*(degree L two s+degree L heavy s) := by
  have h (i) :
      slice (credit L) i+keep L s*degree L two i+mark L i+pivot L s i ≤
      slice (due L) i+2*(degree L two s+degree L heavy s)*base s i := by
    have u := due_all L i
    rw [split_high] at u
    have x := row_balance (Z:=base s i) (tall L i) u
    have v := base_fee H F y i
    have r : 2*(degree L two s+degree L heavy s)*base s i=
        2*(degree L two i+degree L heavy i)*base s i := by
      by_cases e : i=s
      · rw [e]
      simp [base,e]
    rw [r]; unfold mark pivot
    omega
  have t := sumI_mono h
  rw [sumI_add,sumI_add,sumI_add,sumI_mul,sumI_add,sumI_mul,base_sum,Nat.mul_one] at t
  exact t

end Ternary.Magpie
