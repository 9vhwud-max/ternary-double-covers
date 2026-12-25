import Ternary.MartinParity

/-! A second homogeneous slope, with a single parity term. -/
namespace Ternary.Martin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis hiding degree
variable {f : Fin d → Fin d}

open Wagtail


open Magpie
theorem incident (hd : 10≤d) (H : Hub L s o) (F : Routing L s f) :
    10*(d-1)*(2*d-3)+10*sumI (stamp L s) ≤
      5*(d-2)*C L 2+12*C L 3+10 := by
  have v := demand_sum s
  have w : 4*((d-1)*(2*d-3))+20*d=8*d*d+12 := by
    have : d-1+1=d := by omega
    have : 2*d-3+3=2*d := by omega
    grind
  have := net_gross H
  have := paid H
  have := assets hd H
  have := pooled hd H F
  rw [Nat.mul_assoc 10,Nat.mul_assoc 5]
  omega

theorem uniform (hd : 10≤d) (h : Double L) (a : C L 0=0) (b : C L 1=3) :
    10*(d-1)*(2*d-3) ≤ 5*(d-2)*C L 2+12*C L 3+10*(d%2) := by
  obtain ⟨s,y,r⟩ := star h a b
  obtain ⟨o,H⟩ := getHub h a b y r
  obtain ⟨f,F⟩ := routing H
  have := incident hd H F
  by_cases p : d%2=0
  · have u : sumI (stamp L s)≠0 := by
      intro z; have := no_stamp H z; have := c_odd h a b p; omega
    omega
  omega

end Ternary.Martin
