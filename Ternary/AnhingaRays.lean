import Ternary.ZapataSpent

namespace Ternary.Anhinga
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover Heron Pine Auk
open Eider Flamingo Gallinule Hornbill Skua Dotterel Hoatzin
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}

/-! A choice of squares using the two revised prices. -/

section
theorem scalar (a b c : Nat) (hc : c≤1) (h : c*a=0) :
    20*b*a+c*(4*b^2) ≤ 25*a^2+4*b^2 := by
  by_cases h0 : c=0
  · have := Brant.sq_amgm (5*a) (2*b)
    grind
  have : c=1 := by omega
  rw [this,Nat.one_mul] at h
  simp [this,h]

theorem centre (u R O U : Nat) (h : 20*R*O+R*(4*R^2)≤25*U+(4*R^2)*u) :
    2880*(R*O)≤3600*U+240*u*R^2+49*u^2*R := by
  have e := Nat.mul_le_mul_right R (Brant.sq_amgm (7*u) (24*R))
  grind

theorem mix (h : Cell L J v) :
    2880*(rims L J v*opensAt L J v) ≤ 3600*spread2 L J v+
      240*J.length*rims L J v^2+49*J.length^2*rims L J v := by
  apply centre
  have t := total_le J _ _ (fun k hk => scalar _ (rims L J v) _
    (rim_bound L v k) (avoid h hk))
  rw [total_plus,total_scale,scale_back,total_plus,total_scale,total_const] at t
  exact t

theorem collect {u C B DG DGp D R G Gp T R2 U X K F : Nat}
    (cubic_cost : C+8*U≤8*B+4*DG+2*DGp+4*D)
    (opening : 2880*B≤3600*U+240*u*R2+49*u^2*R)
    (fee : 2*DG≤u*G+u^2*X)
    (extra : 2*DGp≤u*Gp+u^2*X)
    (two : 4*R2+3*G≤D+4*2*u*K+u^2*T+4*R)
    (three : 4*U+3*u*(G+Gp)≤6*u^2*K+6*u*F+4*(u*R)) :
    360*C ≤ (60*u+1440)*D+(49*u^2+960*u)*R+
      1560*u^2*K+60*u^3*T+1080*u*F+1080*u^2*X := by
  have e := Nat.mul_le_mul_left (60*u) two
  have z := Nat.zero_le (u*Gp)
  grind

variable (P : Field L J)

theorem pool :
    360*P.sum (fun w => rays L J w^3) ≤
    (60*J.length+1440)*P.sum (fun w => rays L J w^2)+
    (49*J.length^2+960*J.length)*P.sum (rims L J)+1560*J.length^2*P.sum (Zapata.used L J)+
    60*J.length^3*P.sum (storm L)+1080*J.length*P.sum (Zapata.squared L J)+
    1080*J.length^2*P.sum (over L J) := by
  have b := P.le (fun _ hv => mix hv)
  have e := P.le (fun _ hv => fee_product hv)
  have f := P.le (fun _ hv => Kiskadee.large_product hv)
  simp only [P.mul,P.add] at b e f
  exact collect (cubic_rebate P) b e f (Zapata.pair_pool P 2 (by decide)) (Zapata.joint_cost P)
end

/-! Keep the credit for every payable direction in the rim estimate. -/

section
theorem slope (y u : Nat) : 60*u*y^2+210*u^2*y≤360*y^3+75*u^3 := by
  have h := Nat.mul_le_mul_right (90*y+75*u) (Brant.sq_amgm (2*y) u)
  grind

theorem tangent (h : Cell L J v) :
    60*J.length*rays L J v^2+210*J.length^2*rays L J v ≤
      360*rays L J v^3+75*J.length^3*lit L v := by
  by_cases e : countAt L v=2
  · rw [lit,ite_eq_left e,Nat.mul_one]
    exact slope _ _
  have z := ray_limit h
  simp [lit,e] at z
  simp [z]

theorem support (P : Field L J) :
    60*J.length*P.sum (fun v => rays L J v^2)+210*J.length^2*P.sum (rays L J) ≤
      360*P.sum (fun v => rays L J v^3)+75*J.length^3*P.sum (lit L) := by
  simpa only [P.add,P.mul] using P.le fun _ h => tangent h

theorem remove_rays {u D D2 C R L0 A V X W T K F I : Nat}
    (hp : 360*C≤(60*u+1440)*D2+(49*u^2+960*u)*R+
      1560*u^2*K+60*u^3*T+1080*u*F+1080*u^2*X)
    (ht : 60*u*D2+210*u^2*D≤360*C+75*u^3*L0)
    (hs : D2≤u^2*L0) (hr : 2*R+A+2*K≤u*(L0+I)) (ho : 2*R+A≤u*L0)
    (ha : 2*A≤2*D+V) (he : 2*A+W=u*L0+X) :
    71*u^3*L0≤7680*u^2*L0+6044*u^2*K+240*u^3*T+4320*u*F+
      3851*u^2*X+469*u^2*W+420*u^2*V+98*u^3*I := by
  have e1 := Nat.mul_le_mul_left (420*u^2) (show u*L0+X≤2*D+V+W by omega)
  have e2 := Nat.mul_le_mul_left (49*u^2)
    (show 4*R+4*K+X≤u*L0+W+2*u*I by rw [Nat.mul_add] at hr; grind)
  have e3 := Nat.mul_le_mul_left u (show 2*R≤u*L0 by omega)
  grind

theorem over_le (h : Cell L J v) : over L J v ≤ Xantus.drift L J v := by
  by_cases e : countAt L v=2
  · have := Xantus.light h e
    rw [over,ite_eq_left e,use_eq]
    unfold Xantus.drift; omega
  simp [over,e]
end

end Ternary.Anhinga
