import Ternary.MagpieQuartet

/-! Retain the local savings in the global support inequality. -/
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

def saving (L : List (Box d)) (s : Fin d) :=
  mass L tri+2*mass L large+keep L s*mass L two+sumI (mark L)+sumI (pivot L s)

theorem joint (hd : 6≤d) (H : Hub L s o) (F : Routing L s f)
    (y : degree L unit s≤2 ∨ degree L two s=0) :
    20*((d-1)*(2*d-1))+10*saving L s+
      5*((d-6)*(2*degree L unit s+mass L two+mass L tri)) ≤
      10*(d*C L 2)+24*C L 3 := by
  have p := values hd H
  rw [Nat.mul_left_comm d 2, unit_mass H] at p
  have v := demand_sum s
  have w : 4*((d-1)*(2*d-1))+12*d=8*d*d+4 := by
    have : d-1+1=d := by omega
    have : 2*d-1+1=2*d := by omega
    grind
  have := net_gross H
  have := paid H
  have := bank H F y
  unfold saving
  omega

theorem admissible (hd : d%2=0) (H : Hub L s o) (F : Routing L s f)
    (q : C L 2≤2*d+3) : degree L unit s≤2 ∨ degree L two s=0 := by
  have := half L (w₀:=two) rfl s
  have := mass_even L (w₀:=heavy) rfl
  have := vote_mass H F
  have := (mass_floor L).1
  have := unit_mass H
  omega

end Ternary.Magpie
