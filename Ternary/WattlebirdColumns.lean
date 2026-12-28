import Ternary.WattlebirdClip

/-! A strip contributes at most six to one orientation. -/
namespace Ternary.Wattlebird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Wagtail Ibis

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {f : Fin d → Fin d}

theorem column6 (H : Hub L s o) (P : Strip L i j k) (w : Z) :
    col L s o i j k w≤2+bonus s o j k w := by
  by_cases n : j=s ∧ w=o k
  · have u (v : Z) : lit L s o i j k v w≤1 := by
      have := lit_le (L:=L) (s:=s) (o:=o) (i:=i) (j:=j) (k:=k) (v:=v) (w:=w)
      omega
    have := u 0; have := u 1; have := u 2
    rw [bonus,ite_eq_left n]
    simp only [col,sum3]
    omega
  have a := col_even_cap (s:=s) (o:=o) (i:=i) (j:=j) (k:=k) L w
    (by rw [P.col_sum H w (fun a b => n ⟨a,b⟩)]; omega)
  omega

theorem strip_six (H : Hub L s o) (P : Strip L i j k) (a : 0<Xij L i j) :
    clipped L s o i j k≤6 := by
  rw [clipped,strip_offer P a]
  have x := column6 H P 0
  have y := column6 H P 1
  have z := column6 H P 2
  have t := bonus_sum s o j k
  unfold cells
  unfold sum3 at t ⊢
  omega

end Ternary.Wattlebird
