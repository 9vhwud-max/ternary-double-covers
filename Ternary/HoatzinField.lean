import Ternary.HoatzinFunds

namespace Ternary.Hoatzin
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
open Plover Heron Pine Auk
variable {i j k : Fin d} {x y z : Ink}
open Eider
open Flamingo
open Gallinule Skua

/-! The cubic tangent at half the width. -/

section
theorem ray_limit (h : Cell L J v) : rays L J v≤J.length*lit L v := by
  have e (i : Fin d) (hi : i∈J) : arm L v i≤lit L v := by
    by_cases z : loadAt L v i=3
    · have b : countAt L v=2 := by rw [twice h.exactCover,q_point h hi z]
      simp [Flamingo.arm,z,lit,b]
    simp [Flamingo.arm,z]
  have t := total_le _ _ _ e
  rw [total_const,Nat.mul_comm] at t
  exact t

theorem tangent (y u : Nat) :
    4*u*y^2+20*u^2*y≤32*y^3+7*u^3 := by
  have h := Nat.mul_le_mul_right (8*y+7*u) (Brant.sq_amgm (2*y) u)
  grind

theorem touched (h : Cell L J v) :
    4*J.length*rays L J v^2+20*J.length^2*rays L J v ≤
      32*rays L J v^3+7*J.length^3*lit L v := by
  by_cases e : countAt L v=2
  · rw [lit,ite_eq_left e,Nat.mul_one]
    exact tangent _ _
  have z := ray_limit h
  simp [lit,e] at z
  simp [z]

theorem square_ray (h : Cell L J v) :
    rays L J v^2≤J.length^2*lit L v := by
  have t := Nat.mul_le_mul (ray_limit h) (ray_limit h)
  rw [Nat.pow_two,Nat.pow_two]
  by_cases e : countAt L v=2
  · simpa [lit,e] using t
  simpa [lit,e] using t

variable (P : Field L J)

theorem support :
    4*J.length*P.sum (fun v => rays L J v^2)+20*J.length^2*P.sum (rays L J) ≤
      32*P.sum (fun v => rays L J v^3)+7*J.length^3*P.sum (lit L) := by
  have h := P.le fun _ h => touched h
  simpa only [P.add,P.mul] using h

theorem square_limit :
    P.sum (fun v => rays L J v^2)≤J.length^2*P.sum (lit L) := by
  rw [←P.mul]
  exact P.le (fun _ h => square_ray h)
end

/-! Elimination of the higher moments without division by the width. -/

section
/-- Eliminate the first three moments of the full directions. -/
theorem cancel_rays {u D D2 C R L0 A V X W T Y Z : Nat}
    (hp : 16*C≤(2*u+64)*D2+(u^2+264*u)*R+184*u^2*Y+66*u^3*T+192*u*Z+48*u^2*X)
    (ht : 4*u*D2+20*u^2*D≤32*C+7*u^3*L0)
    (hs : D2≤u^2*L0) (hr : 2*R+A≤u*L0) (ha : 2*A≤2*D+V)
    (he : 2*A+W=u*L0+X) :
    5*u^3*L0≤784*u^2*L0+736*u^2*Y+264*u^3*T+768*u*Z+
      171*u^2*X+21*u^2*W+20*u^2*V := by
  have e1 := Nat.mul_le_mul_left (20*u^2) (show u*L0+X≤2*D+V+W by omega)
  have e2 := Nat.mul_le_mul_left (u^2) (show 4*R+X≤u*L0+W by omega)
  have e3 := Nat.mul_le_mul_left u (show 2*R≤u*L0 by omega)
  grind

/-- Eliminate the second moment of non-live heavy directions.
Here Y is the first such moment. -/
theorem cancel_heavy {u L0 M V V2 T X W Y Z : Nat}
    (h : 5*u^3*L0≤784*u^2*L0+736*u^2*Y+264*u^3*T+768*u*Z+
      171*u^2*X+21*u^2*W+20*u^2*V)
    (he : Y+V=u*T) (hf : Z+2*u*V=u^2*T+V2)
    (ha : 4*V≤(3*u+2)*T+2*W) (hb : 4*V2≤(3*u+2)*V+u*W)
    (hm : 2*L0+4*T≤M) :
    5*u*L0≤2044*Y+397*W+171*X+392*M := by
  by_cases z : u=0
  · simp [z]
  have b : 4*Z+5*u*V≤4*u^2*T+2*V+u*W := by grind
  have e1 := Nat.mul_le_mul_left u b
  have e2 := congrArg (fun n => u^2*n) he
  have e3 := Nat.mul_le_mul_left u (show V≤u*T by omega)
  have e4 := Nat.mul_le_mul_left (u^2) (show u*T≤4*Y+2*T+2*W by grind)
  have e5 := Nat.mul_le_mul_left (u^2) hm
  apply Nat.le_of_mul_le_mul_left _ (show 0<u^2 from Nat.pow_pos (by omega))
  grind

/-- Trade the forced light deficit for an estimate of all live incidences. -/
theorem cancel_light {u L0 M S A V T X W Y : Nat}
    (h : 5*u*L0≤2044*Y+397*W+171*X+392*M)
    (he : Y+V=u*T) (ha : 4*V≤(3*u+2)*T+2*W)
    (hm : 2*L0+4*T≤M) (hs : S=2*A+2*V) (hx : 2*A+W=u*L0+X) :
    2084*S≤1037*u*M+2426*X+794*M := by
  have t : u*T≤4*Y+2*T+2*W := by grind
  have e := Nat.mul_le_mul_left u hm
  grind
end

/-! A lower bound for the combined deficit and a new clean-grid estimate. -/

section
variable (P : Field L J)

theorem point_total :
    2*P.sum (lit L)+4*P.sum (storm L)≤P.sum (countAt L) := by
  rw [←P.mul,←P.mul,←P.add]
  exact P.le fun v _ => mass_points L v

theorem weighted_light :
    2*P.sum (lightDegree L J)+P.sum (under L J)=
      J.length*P.sum (lit L)+P.sum (over L J) := by
  rw [←P.mul,←P.mul,←P.add,←P.add]
  exact P.eqSum fun v _ => light_first L J v

theorem weighted_heavy :
    P.sum (account L J)+P.sum (heavyDegree L J)=J.length*P.sum (storm L) := by
  rw [←P.add,←P.mul]
  exact P.eqSum fun v _ => heavy_first L J v

theorem weighted_square :
    P.sum (offSquare L J)+2*J.length*P.sum (heavyDegree L J)=
    J.length^2*P.sum (storm L)+P.sum (heavySecond L J) := by
  rw [←P.mul,←P.mul,←P.add,←P.add]
  exact P.eqSum fun v _ => heavy_second L J v

theorem weighted_all :
    P.sum (useAt L J)=2*P.sum (lightDegree L J)+2*P.sum (heavyDegree L J) := by
  rw [←P.mul,←P.mul,←P.add]
  exact P.eqSum fun v h => both h.exactCover J v

theorem forced :
    5*J.length*P.sum (lit L)≤2044*P.sum (account L J)+397*P.sum (under L J)+
      171*P.sum (over L J)+392*P.sum (countAt L) :=
  cancel_heavy
    (cancel_rays (Gallinule.price P) (support P) (square_limit P)
      (rim_budget P) (arm_budget P) (weighted_light P))
    (weighted_heavy P) (weighted_square P) (charge P) (second_charge P) (point_total P)

theorem grid_estimate :
    2084*P.sum (useAt L J) ≤ 1037*J.length*P.sum (countAt L)+
      2426*P.sum (over L J)+794*P.sum (countAt L) :=
  cancel_light (forced P) (weighted_heavy P) (charge P) (point_total P)
    (weighted_all P) (weighted_light P)
end

end Ternary.Hoatzin
