import Ternary.AnhingaRays

namespace Ternary.Anhinga
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover Heron Pine Auk
open Eider Flamingo Gallinule Hornbill Skua Dotterel Hoatzin
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}

/-! Keep surplus mass until the heavy payment has been eliminated. -/

section
theorem replace_idle {u L0 V X W T K F J1 J2 I H : Nat}
    (h : 71*u^3*L0≤7680*u^2*L0+6044*u^2*K+240*u^3*T+4320*u*F+
      3851*u^2*X+469*u^2*W+420*u^2*V+98*u^3*I)
    (hf : 4*K≤3*J1+3*H+u*I)
    (hs : 16*F≤9*J2+21*u*H+7*u^2*I)
    (hx : X≤H) :
    71*u^3*L0≤7680*u^2*L0+4533*u^2*J1+240*u^3*T+2430*u*J2+
      14054*u^2*H+469*u^2*W+420*u^2*V+3499*u^3*I := by
  have h1 := Nat.mul_le_mul_left (1511*u^2) hf
  have h2 := Nat.mul_le_mul_left (270*u) hs
  have h3 := Nat.mul_le_mul_left (u^2) hx
  grind

theorem replace_heavy {u L0 M V V2 W T J1 J2 I H : Nat}
    (h : 71*u^3*L0≤7680*u^2*L0+4533*u^2*J1+240*u^3*T+2430*u*J2+
      14054*u^2*H+469*u^2*W+420*u^2*V+3499*u^3*I)
    (he : J1+V=u*T) (hf : J2+2*u*V=u^2*T+V2)
    (hb : 4*V2≤(3*u+2)*V+u*W) (ha : 4*V≤(3*u+2)*T+2*W)
    (hm : 2*L0+4*T≤M) :
    142*u*(L0+2*T) ≤ 15857*J1+2931*W+28108*H+6998*u*I+7680*M := by
  by_cases hz : u=0
  · simp [hz]
  have b : 4*J2+5*u*V≤4*u^2*T+2*V+u*W := by grind
  have e1 := Nat.mul_le_mul_left u b
  have e2 := congrArg (fun n => u^2*n) he
  have e3 := Nat.mul_le_mul_left u (show V≤u*T by omega)
  have e4 := Nat.mul_le_mul_left (u^2) hm
  have e5 := Nat.mul_le_mul_left (u^2) (show u*T≤4*J1+2*T+2*W by grind)
  apply Nat.le_of_mul_le_mul_left _ (show 0<u^2 from Nat.pow_pos (by omega))
  grind

theorem remove_idle {u L0 M S A V X W T J1 I H : Nat}
    (h : 142*u*(L0+2*T) ≤ 15857*J1+2931*W+28108*H+6998*u*I+7680*M)
    (he : J1+V=u*T)
    (hm : M=2*L0+4*T+2*I) (hs : S=2*A+2*V) (hx : 2*A+W=u*L0+X)
    (hd : X≤H) :
    31714*S≤15573*u*M+144146*H+30720*M := by
  have e := congrArg (fun n => u*n) hm
  have r := Nat.zero_le (u*I)
  grind
end

/-! A local estimate using the maximum over all pairs. -/

section
variable (P : Field L J)

theorem loss_comparison : P.sum (over L J) ≤ P.sum (Xantus.drift L J) :=
  P.le (fun _ hv => over_le hv)

theorem field_shortage :
    142*J.length*(P.sum (lit L)+2*P.sum (storm L)) ≤
    15857*P.sum (account L J)+2931*P.sum (under L J)+28108*P.sum (Xantus.drift L J)+
      6998*J.length*P.sum (Yelkouan.excessMass L)+7680*P.sum (countAt L) :=
  replace_heavy (replace_idle
    (remove_rays (pool P) (support P) (square_limit P) (Zapata.shared P)
      (rim_budget P) (arm_budget P) (weighted_light P))
    (Zapata.first_cost P) (Zapata.second_cost P) (loss_comparison P))
    (weighted_heavy P) (weighted_square P) (second_charge P) (Hoatzin.charge P) (point_total P)

/-- All clean fields, without a restriction on multiplicity. -/
theorem grid_price :
    31714*P.sum (useAt L J)≤15573*J.length*P.sum (countAt L)+
      144146*P.sum (Xantus.drift L J)+30720*P.sum (countAt L) :=
  remove_idle (field_shortage P) (weighted_heavy P) (Zapata.full_mass P)
    (weighted_all P) (weighted_light P) (loss_comparison P)
end

end Ternary.Anhinga
