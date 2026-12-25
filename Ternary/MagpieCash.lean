import Ternary.MagpieJoint

/-! A parity dichotomy for two successive even-dimensional ranks. -/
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

theorem savings_six {C U B T V R M P : Nat} (hd : d%2=0)
    (c : C=2*d+1 ∨ C=2*d+3)
    (b : B%2=0) (t : T%2=0) (v : V%2=0) (r : R%2=0)
    (votes : 2*(d-1)+T≤2*R)
    (w : V=0 → 2*U+2*B+4*R=2*C+T)
    (one : T+V≤2 → 2*(R+1)≤2*d+P)
    (two' : T≤4 → V=0 → 2*(R+1)≤2*d+T+P)
    (mark' : V=0 → 2*U≤M+T)
    (four' : T=0 → V=0 → 1≤U → 4*R+2*U+4≤4*d+P+M) :
    6≤T+2*V+(if U=0 then 1 else 0)*B+M+P := by
  by_cases q : 6≤T+2*V
  · omega
  by_cases j : 0<V
  · have := one (by omega)
    omega
  have j' : V=0 := by omega
  specialize w j'
  by_cases a : 4≤T
  · have := two' (by omega) j'
    omega
  specialize one (by omega)
  by_cases y : T=0
  · have := four' y j' (by omega)
    omega
  specialize mark' j'
  split <;> omega

theorem cash (hd : d%2=0) (H : Hub L s o) (F : Routing L s f)
    (q : C L 2=2*d+1 ∨ C L 2=2*d+3) : 6≤saving L s := by
  have w := (mass_floor L).2
  rw [unit_mass H] at w
  exact savings_six hd q (mass_even L (w₀:=two) rfl) (mass_even L (w₀:=tri) rfl)
    (mass_even L (w₀:=large) rfl) (mass_even L (w₀:=heavy) rfl)
    (vote_mass H F) w (pivot_one H F) (pivot_two H F) (marks H F) (strong H F)

end Ternary.Magpie
