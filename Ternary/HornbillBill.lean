import Ternary.HornbillSecond

namespace Ternary.Hornbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
open Plover Heron Pine Auk
variable {i j k : Fin d} {x y z : Ink}
open Eider
open Flamingo
open Gallinule

/-! Keeping the full fork rebate through the cubic summation. -/

section
open Dotterel

noncomputable def wideFees (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  total J (fun i => total J (large L v i))

theorem wide_le (L : List (Box d)) (J : List (Fin d)) (v : Window d) :
    wideFees L J v≤fees L J v :=
  total_le J _ _ fun i _ => total_le J _ _ fun j _ => large_le L v i j

theorem net_total (h : Cell L J v) :
    tripleTotal J (net L v)+spread2 L J v=rims L J v*opensAt L J v := by
  have e : tripleTotal J (fun i j k => net L v i j k+prongs L v i k j)=
      tripleTotal J (fun i j k => rim L v i*door L v j k) :=
    equal_on J fun i hi => equal_on J fun j hj =>
      equal_on J fun k _ => net_exact h hi hj k
  have t : tripleTotal J (fun i j k => prongs L v i k j)=spread2 L J v := by
    rw [←sum_prongs]
    exact equal_on J fun i _ => transpose J J (fun j k => prongs L v i k j)
  have a : tripleTotal J (fun i j k => net L v i j k+prongs L v i k j)=
      tripleTotal J (net L v)+tripleTotal J (fun i j k => prongs L v i k j) := by
    simp only [tripleTotal,total_plus]
  rw [a,t] at e
  rw [e]
  simp only [tripleTotal,total_scale,scale_back,rims,opensAt]

theorem sum_revised (h : Cell L J v) (hj : J.Nodup) :
    tripleTotal J (revised L v)+4*spread2 L J v =
      rays L J v*(fees L J v+wideFees L J v)+
        4*(rims L J v*opensAt L J v)+rays L J v^2 := by
  have t : tripleTotal J (fun k i j => net L v j i k)=
      tripleTotal J (fun k i j => net L v i j k) :=
    equal_on J fun k _ => transpose J J (fun i j => net L v j i k)
  have b : tripleTotal J (fun k i j => bothFees L v i j k)=
      rays L J v*(fees L J v+wideFees L J v) := by
    simp only [tripleTotal,bothFees,total_scale,total_plus,scale_back,rays,fees,wideFees]
  have a : tripleTotal J (revised L v)=
      tripleTotal J (fun k i j => bothFees L v i j k)+
      2*(tripleTotal J (fun k i j => net L v i j k)+
        tripleTotal J (fun k i j => net L v j i k))+tripleTotal J (diagonal L v) := by
    unfold tripleTotal revised
    simp only [total_plus,total_scale]
  rw [a,t,b,←rotate_total J (net L v),sum_diagonal L v hj,←net_total h]
  omega

variable (P : Field L J)

theorem settling :
    P.sum (fun v => tripleTotal J (angle L v))+4*P.sum (spread2 L J) ≤
      P.sum (fun v => rays L J v*(fees L J v+wideFees L J v))+
      4*P.sum (fun v => rims L J v*opensAt L J v)+P.sum (fun v => rays L J v^2) := by
  have b : P.sum (fun v => tripleTotal J (angle L v)) ≤
      P.sum (fun v => tripleTotal J (revised L v)) := by
    simp only [tripleTotal,P.swap]
    exact total_le J _ _ fun k hk => total_le J _ _ fun i hi =>
      total_le J _ _ fun j hj => angle_charge P hk hi hj
  have e := P.eqSum (fun _ h => sum_revised h P.nodup)
  simp only [P.add,P.mul] at e
  omega

theorem finish (a b c : Nat) :
    2*(a*(b+c))+2*a*(b+a)=4*(a*b)+2*(a*c)+2*a^2 := by grind

/-- The matched-angle bound with the fork rebate retained and the
additional fee confined to pages of area at least twelve. -/
theorem cubic_rebate :
    P.sum (fun v => rays L J v^3)+8*P.sum (spread2 L J) ≤
      8*P.sum (fun v => rims L J v*opensAt L J v)+
      4*P.sum (fun v => rays L J v*fees L J v)+
      2*P.sum (fun v => rays L J v*wideFees L J v)+4*P.sum (fun v => rays L J v^2) := by
  have a := P.le (fun v _ => point_price L v P.nodup)
  rw [P.add,P.mul] at a
  have b := settling P
  have e := P.eqSum (fun v _ => finish (rays L J v) (fees L J v) (wideFees L J v))
  rw [P.add,P.mul,P.add,P.add,P.mul,P.mul,P.mul] at e
  omega
end

end Ternary.Hornbill
