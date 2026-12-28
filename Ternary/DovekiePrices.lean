import Ternary.DovekieBase

/-! Joint induction for zero, one and two permitted point probes. -/
namespace Ternary.Dovekie
open Lower Chart
set_option maxHeartbeats 2620000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Bulbul DawnMix
open scoped Classical
variable {d : Nat} {A M : List (Box (d+1))} {B P : List (Box (d+2))}
variable {T : Cut → Prop} {y : Cut} {w : Window d}

def Letters (B P : List (Box (d+2))) (T : Cut → Prop) :=
  ∀ v : Fin 3, Bonds (branch (some v) B) (branch (some v) P) T

def Residual (B P : List (Box (d+2))) :=
  Bonds (branch none B) (branch none P) (common B)
variable (L : Letters B P T) (S : Residual B P)
include L S

theorem full_step (t : num T=0) :
    2^(d+2)+live B ≤ B.length+P.length := by
  have a := (L 0).full t
  have b := (L 1).full t
  have c := (L 2).full t
  have k := cut_cost B P
  have f := take_live B
  simp only [Greylag.four,q] at k f
  rw [Nat.pow_succ]
  by_cases z : num (common B)=0
  · have r := S.full z
    omega
  have w := S.wide
  have h (v : Fin 3) := active
    (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero z) (width_common B v))
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have x : live B≤1 := by unfold live;split <;> decide
  omega

theorem one_step (t : num T≤1) :
    2^(d+2) ≤ B.length+P.length := by
  have k := cut_cost B P
  simp only [Greylag.four,q] at k
  rw [Nat.pow_succ]
  by_cases z : num (common B)≤2
  · have a := (L 0).one t
    have b := (L 1).one t
    have c := (L 2).one t
    have f := S.two z
    omega
  have a := (L 0).wide
  have b := (L 1).wide
  have c := (L 2).wide
  have f := S.wide
  have x := width_common B 0
  have y := width_common B 1
  have w := width_common B 2
  omega

theorem two_step (t : num T≤2) :
    2^(d+2) ≤ B.length+P.length+1 := by
  have k := cut_cost B P
  simp only [Greylag.four,q] at k
  rw [Nat.pow_succ]
  by_cases z : num (common B)≤1
  · have a := (L 0).two t
    have b := (L 1).two t
    have c := (L 2).two t
    have f := S.one z
    omega
  have a := (L 0).wide
  have b := (L 1).wide
  have c := (L 2).wide
  have f := S.wide
  have x := width_common B 0
  have y := width_common B 1
  have w := width_common B 2
  omega

end Ternary.Dovekie
