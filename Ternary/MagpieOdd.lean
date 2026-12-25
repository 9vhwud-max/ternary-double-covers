import Ternary.MagpieEven

/-! A first improvement at the next two even ranks in odd dimension. -/
namespace Ternary.Magpie
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis
variable {f : Fin d → Fin d}

open Wagtail

theorem odd_savings {C U B T V R M P : Nat} (hd : d%2=1)
    (c : C=2*d ∨ C=2*d+2)
    (b : B%2=0) (t : T%2=0) (v : V%2=0) (r : R%2=0)
    (votes : 2*(d-1)+T≤2*R)
    (w : V=0 → 2*U+2*B+4*R=2*C+T)
    (one : T+V≤2 → 2*(R+1)≤2*d+P)
    (mark' : V=0 → 2*U≤M+T) :
    4≤T+2*V+(if U=0 then 1 else 0)*B+M+P ∨
      (C=2*d ∧ 2≤2*U+B+T ∧ 2≤T+2*V+(if U=0 then 1 else 0)*B+M+P) := by
  by_cases q : 4≤T+2*V
  · left; omega
  have z : V=0 := by omega
  specialize w z
  specialize mark' z
  specialize one (by omega)
  split <;> omega

theorem odd_cash (hd : d%2=1) (H : Hub L s o) (F : Routing L s f)
    (q : C L 2=2*d ∨ C L 2=2*d+2) :
    4≤saving L s ∨
      (C L 2=2*d ∧ 2≤2*degree L unit s+mass L two+mass L tri ∧ 2≤saving L s) := by
  have w := (mass_floor L).2
  rw [unit_mass H] at w
  exact odd_savings hd q (mass_even L (w₀:=two) rfl) (mass_even L (w₀:=tri) rfl)
    (mass_even L (w₀:=large) rfl) (mass_even L (w₀:=heavy) rfl)
    (vote_mass H F) w (pivot_one H F) (marks H F)

theorem odd_ok (H : Hub L s o) (F : Routing L s f)
    (q : C L 2≤2*d+2) : degree L unit s≤2 ∨ degree L two s=0 := by
  have := half L (w₀:=two) rfl s
  have := vote_mass H F
  have := (mass_floor L).1
  have := unit_mass H
  omega

theorem odd_bound (hd : 7≤d) (od : d%2=1)
    (h : Double L) (a : C L 0=0) (b : C L 1=3)
    (q : C L 2=2*d ∨ C L 2=2*d+2) :
    10*(d-1)*(2*d-1)+(if d=7 ∧ C L 2=14 then 15 else 20) ≤
    5*d*C L 2+12*C L 3 := by
  obtain ⟨s,y,r⟩ := star h a b
  obtain ⟨o,H⟩ := getHub h a b y r
  obtain ⟨f,F⟩ := routing H
  have v := joint (by omega) H F (odd_ok H F (by omega))
  rw [Nat.mul_assoc 10,Nat.mul_assoc 5]
  rcases odd_cash od H F q with c|⟨i,j,k⟩
  · split <;> omega
  have t := Nat.mul_le_mul_left (d-6) j
  split <;> omega

theorem nine {B : List (Box 9)} (h : Double B) (a : C B 0=0) (b : C B 1=3)
    (c : C B 2=18) : 49≤C B 3 := by
  have v := odd_bound (by decide) (by decide) h a b (.inl c)
  rw [ite_eq_right (show ¬(9=7 ∧ C B 2=14) from fun e => absurd e.1 (by decide))] at v
  have r := Hazel.mod32 h
  rw [a,b,c] at r
  omega

end Ternary.Magpie
