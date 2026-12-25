import Ternary.MagpieBank

/-! Each extra incidence at a vertex meets a neighbour, except for two threes. -/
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

theorem pivot_local {H G A V S : Nat} (g : H=A+G+V)
    (one : 1≤H+S) (s : S≤1) :
    (A+V≤1 → 2*(H+S)≤2+ (2*G*(H-1)+2*S*H)) ∧
    (A≤2 → V=0 → 2*(H+S)≤2+A+(2*G*(H-1)+2*S*H)) := by
  by_cases q : S=1
  · rw [q,Nat.mul_one]; omega
  have z : S=0 := by omega
  rw [z,Nat.mul_zero,Nat.zero_mul]
  by_cases p : 1≤G
  · have t := Nat.mul_le_mul_right (H-1) (show 2≤2*G by omega)
    omega
  omega

theorem pivot_one (H : Hub L s o) (F : Routing L s f)
    (q : mass L tri + mass L large ≤ 2) :
    2*(mass L heavy+1)≤2*d+sumI (pivot L s) := by
  have t (i) : 2*(degree L heavy i+base s i)≤2+pivot L s i := by
    have := half L (w₀:=tri) rfl i
    have := half_five L i
    exact (pivot_local (tall L i) (lines H F i) (by unfold base; split <;> decide)).1 (by omega)
  have g := sumI_mono t
  rw [sumI_mul,sumI_add,base_sum,sumI_add,p_one] at g
  exact g

theorem pivot_two (H : Hub L s o) (F : Routing L s f)
    (q : mass L tri≤4) (v : mass L large=0) :
    2*(mass L heavy+1)≤2*d+mass L tri+sumI (pivot L s) := by
  have t (i) : 2*(degree L heavy i+base s i)≤2+degree L tri i+pivot L s i := by
    have := half L (w₀:=tri) rfl i
    have := half_five L i
    exact (pivot_local (tall L i) (lines H F i) (by unfold base; split <;> decide)).2
      (by omega) (by omega)
  have g := sumI_mono t
  rw [sumI_mul,sumI_add,base_sum,sumI_add,sumI_add,p_one] at g
  exact g

theorem marks (H : Hub L s o) (F : Routing L s f) (q : mass L large=0) :
    2*degree L unit s≤sumI (mark L)+mass L tri := by
  have t (i) : 2*unit (Xij L s i) ≤ mark L i+2*low L s f i := by
    by_cases e : i=s
    · subst i; simp [unit,Xij]
    have r := unit_count H e
    rw [Xij_symm L s i,←r,mark]
    by_cases p : 1≤degree L four i
    · have := Nat.mul_le_mul_left (2*degree L unit i) p
      omega
    have g := (F i e).heavy
    have l : large (Xij L i (f i))≤degree L large i :=
      sumI_ge (fun j => large (Xij L i j)) (f i)
    have a : four (Xij L i (f i))≤degree L four i :=
      sumI_ge (fun j => four (Xij L i j)) (f i)
    have := half L (w₀:=large) rfl i
    have z : Xij L i (f i)=3 := by
      change (if 5≤Xij L i (f i) then 1 else 0)≤_ at l
      change (if 4≤Xij L i (f i) ∧ Xij L i (f i)≠5 then 1 else 0)≤_ at a
      split at l <;> split at a <;> omega
    have u : degree L unit i≤1 := by rw [r,unit]; split <;> decide
    rw [low,ite_eq_right e,tri,ite_eq_left z]
    omega
  have r := sumI_mono t
  rw [sumI_mul,sumI_add,sumI_mul] at r
  change 2*degree L unit s≤sumI (mark L)+2*sumI (low L s f) at r
  have := low_total H F
  omega

end Ternary.Magpie
