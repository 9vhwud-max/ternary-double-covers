import Ternary.MagpiePivot

/-! If all heavy edges have size four, count the central and blank interactions together. -/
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

theorem quad {H U : Nat} :
    (1≤H → 4*H+2*U≤4+2*H*(H-1)+2*U*H) ∧
    (1≤U → 4*H≤2*H*(H-1)+2*H+2*U*H) := by
  constructor
  · intro p
    have := Nat.mul_le_mul_left (2*U) p
    by_cases e : 2≤H
    · have := Nat.mul_le_mul_right (H-1) (show 4≤2*H by omega)
      omega
    have z : H=1 := by omega
    rw [z]; omega
  intro p
  have := Nat.mul_le_mul_right H (show 2≤2*U by omega)
  omega

theorem strong (H : Hub L s o) (F : Routing L s f)
    (a : mass L tri=0) (v : mass L large=0) (u : 1≤degree L unit s) :
    4*mass L heavy+2*degree L unit s+4≤4*d+sumI (pivot L s)+sumI (mark L) := by
  have t (i) : 4*degree L heavy i+2*unit (Xij L s i)+4*base s i≤4+pivot L s i+mark L i := by
    have g : degree L four i=degree L heavy i := by
      have := half L (w₀:=tri) rfl i
      have := half_five L i
      have := tall L i; omega
    unfold pivot mark; rw [g]
    by_cases e : i=s
    · subst i
      have := (quad (H:=degree L heavy s)).2 u
      rw [unit,base,ite_eq_left rfl,show Xij L s s=0 by simp [Xij],ite_eq_right (by decide)]
      omega
    rw [Xij_symm L s i,← unit_count H e,base,ite_eq_right e,Nat.mul_zero,Nat.zero_mul]
    have h := lines H F i; rw [base,ite_eq_right e] at h
    have := (quad (H:=degree L heavy i) (U:=degree L unit i)).1 (by omega)
    omega
  have q := sumI_mono t
  rw [sumI_add,sumI_add,sumI_mul,sumI_mul,sumI_mul,base_sum,sumI_add,sumI_add,p_one] at q
  exact q

end Ternary.Magpie
