import Ternary.JacanaSum

namespace Ternary.Kiskadee
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
open Plover Heron Pine Auk
variable {i j k : Fin d} {x y z : Ink}
open Eider
open Flamingo
open Gallinule
open Hornbill
open Skua

/-! A weighted square and the two simultaneous opening bounds. -/

section
open Dotterel

theorem weighted (a b c : Nat) (hc : c≤1) (h : c*a=0) :
    768*b*a+c*(144*b^2) ≤ 1024*a^2+144*b^2 := by
  by_cases h0 : c=0
  · have := Brant.sq_amgm (32*a) (12*b)
    grind
  have : c=1 := by omega
  rw [this,Nat.one_mul] at h
  simp [this,h]

theorem shift_mix (u R O U : Nat) (h : 768*R*O+R*(144*R^2)≤1024*U+(144*R^2)*u) :
    768*(R*O)≤1024*U+72*u*R^2+9*u^2*R := by
  have e := Nat.mul_le_mul_right (9*R) (Brant.sq_amgm u (4*R))
  grind

theorem openings (h : Cell L J v) :
    768*(rims L J v*opensAt L J v) ≤ 1024*spread2 L J v+
      72*J.length*rims L J v^2+9*J.length^2*rims L J v := by
  apply shift_mix
  have t := total_le J _ _ (fun k hk => weighted _ (rims L J v) _
    (rim_bound L v k) (avoid h hk))
  rw [total_plus,total_scale,scale_back,total_plus,total_scale,total_const] at t
  exact t

theorem large_product (h : Cell L J v) :
    2*(rays L J v*wideFees L J v)≤J.length*wideFees L J v+J.length^2*over L J v := by
  have t := Nat.mul_le_mul_right (wideFees L J v) (ray_cap h)
  have f := Nat.mul_le_mul_left (over L J v)
    (Nat.le_trans (wide_le L J v) (fee_cap L J v))
  rw [Nat.add_mul,Nat.mul_assoc] at t
  rw [Nat.mul_comm _ (J.length^2)] at f
  omega

theorem collect {u C B DG DGp D R G Gp T R2 U X Y Z : Nat}
    (cubic_cost : C+8*U≤8*B+4*DG+2*DGp+4*D)
    (mix : 768*B≤1024*U+72*u*R2+9*u^2*R)
    (fee : 2*DG≤u*G+u^2*X)
    (extra : 2*DGp≤u*Gp+u^2*X)
    (two : 4*R2+3*G≤D+4*2*u*Y+u^2*T+4*R)
    (three : 4*U+3*u*(G+Gp)≤6*u^2*Y+6*u*Z+4*(u*R))
    (fork : 4*U≤u^3*T+3*u*Z+4*(u*R)) :
    96*C ≤ (18*u+384)*D+(9*u^2+328*u)*R+
      420*u^2*Y+36*u^3*T+330*u*Z+288*u^2*X := by
  have e := Nat.mul_le_mul_left (18*u) two
  have z := Nat.zero_le (u*Gp)
  grind

variable (P : Field L J)

/-- Price the remaining mixed moments after the rebate.
Two copies of the opening moment are never paid independently. -/
theorem pool :
    96*P.sum (fun w => rays L J w^3) ≤
    (18*J.length+384)*P.sum (fun w => rays L J w^2)+
    (9*J.length^2+328*J.length)*P.sum (rims L J)+420*J.length^2*P.sum (account L J)+
    36*J.length^3*P.sum (storm L)+330*J.length*P.sum (offSquare L J)+
    288*J.length^2*P.sum (over L J) := by
  have b := P.le (fun _ hv => openings hv)
  have e := P.le (fun _ hv => fee_product hv)
  have f := P.le (fun _ hv => large_product hv)
  simp only [P.mul,P.add] at b e f
  exact collect (cubic_rebate P) b e f
    (joint P 2 (by decide)) (Jacana.relaxed P) (forks_relaxed P)
end

/-! A positive heavy term on the left side of the grid estimate. -/

section
open Hoatzin

theorem slope (y u : Nat) :
    72*u*y^2+216*u^2*y≤384*y^3+78*u^3 := by
  have h := Nat.mul_le_mul_right (96*y+78*u) (Brant.sq_amgm (2*y) u)
  grind

theorem light_slope (h : Cell L J v) :
    72*J.length*rays L J v^2+216*J.length^2*rays L J v ≤
      384*rays L J v^3+78*J.length^3*lit L v := by
  by_cases e : countAt L v=2
  · rw [lit,ite_eq_left e,Nat.mul_one]
    exact slope _ _
  have z := ray_limit h
  simp [lit,e] at z
  simp [z]

theorem remove_rays {u D D2 C R L0 A V X W T Y Z : Nat}
    (hp : 96*C≤(18*u+384)*D2+(9*u^2+328*u)*R+420*u^2*Y+36*u^3*T+330*u*Z+288*u^2*X)
    (ht : 72*u*D2+216*u^2*D≤384*C+78*u^3*L0)
    (hs : D2≤u^2*L0) (hr : 2*R+A≤u*L0) (ha : 2*A≤2*D+V)
    (he : 2*A+W=u*L0+X) :
    21*u^3*L0≤2192*u^2*L0+1680*u^2*Y+144*u^3*T+1320*u*Z+
      1035*u^2*X+117*u^2*W+108*u^2*V := by
  have e1 := Nat.mul_le_mul_left (108*u^2) (show u*L0+X≤2*D+V+W by omega)
  have e2 := Nat.mul_le_mul_left (9*u^2) (show 4*R+X≤u*L0+W by omega)
  have e3 := Nat.mul_le_mul_left u (show 2*R≤u*L0 by omega)
  grind

/-- Retain a positive coefficient of heavy mass on the left.
No estimate on its total population is needed. -/
theorem remove_heavy {u L0 M V V2 T X W Y Z : Nat}
    (h : 21*u^3*L0≤2192*u^2*L0+1680*u^2*Y+144*u^3*T+1320*u*Z+
      1035*u^2*X+117*u^2*W+108*u^2*V)
    (he : Y+V=u*T) (hf : Z+2*u*V=u^2*T+V2)
    (hb : 4*V2≤(3*u+2)*V+u*W)
    (hm : 2*L0+4*T≤M) :
    21*u*L0+78*u*T≤3222*Y+447*W+1035*X+1096*M := by
  by_cases z : u=0
  · simp [z]
  have b : 4*Z+5*u*V≤4*u^2*T+2*V+u*W := by grind
  have e1 := Nat.mul_le_mul_left u b
  have e2 := congrArg (fun n => u^2*n) he
  have e3 := Nat.mul_le_mul_left u (show V≤u*T by omega)
  have e4 := Nat.mul_le_mul_left (u^2) hm
  have e5 := Nat.zero_le (u^2*T)
  apply Nat.le_of_mul_le_mul_left _ (show 0<u^2 from Nat.pow_pos (by omega))
  grind

theorem all_live {u L0 M S A V T X W Y : Nat}
    (h : 21*u*L0+78*u*T≤3222*Y+447*W+1035*X+1096*M)
    (he : Y+V=u*T)
    (hm : 2*L0+4*T≤M) (hs : S=2*A+2*V) (hx : 2*A+W=u*L0+X) :
    531*S≤262*u*M+876*X+366*M := by
  have e := Nat.mul_le_mul_left u hm
  grind

variable (P : Field L J)

theorem tangent_sum :
    72*J.length*P.sum (fun v => rays L J v^2)+216*J.length^2*P.sum (rays L J) ≤
      384*P.sum (fun v => rays L J v^3)+78*J.length^3*P.sum (lit L) := by
  have h := P.le fun _ h => light_slope h
  simpa only [P.add,P.mul] using h

theorem shortfall :
    21*J.length*P.sum (lit L)+78*J.length*P.sum (storm L)≤
      3222*P.sum (account L J)+447*P.sum (under L J)+
      1035*P.sum (over L J)+1096*P.sum (countAt L) :=
  remove_heavy
    (remove_rays (pool P) (tangent_sum P) (square_limit P)
      (rim_budget P) (arm_budget P) (weighted_light P))
    (weighted_heavy P) (weighted_square P) (second_charge P) (point_total P)

theorem grid_bound :
    531*P.sum (useAt L J) ≤ 262*J.length*P.sum (countAt L)+
      876*P.sum (over L J)+366*P.sum (countAt L) :=
  all_live (shortfall P) (weighted_heavy P) (point_total P)
    (weighted_all P) (weighted_light P)
end

end Ternary.Kiskadee
