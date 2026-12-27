import Ternary.YelkouanSheets

namespace Ternary.Yelkouan
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover Heron Pine Auk
open Eider Flamingo Gallinule Hornbill Skua Dotterel Hoatzin
open Jacana
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}

/-! Only the idle directions on lines touching light points can be charged. -/

section
section
variable (P : Field L J)

theorem two_bills (hi : i∈J) (hj : j∈J) :
    P.sum (fun w => charge L w i j)≤P.sum (fun w => payment L w i j) := by
  by_cases ij : i=j
  · subst j
    apply P.le
    intro w _
    simp [Jacana.charge,large,bad]
  have q := P.le (fun _ h => page_payment h hi hj ij)
  simp only [sheet_area,P.shift j hj,P.shift i hi] at q
  omega

theorem three_bills (hi : i∈J) (hj : j∈J) (hk : k∈J) :
    4*P.sum (fun w => prongs L w i j k)+3*P.sum (fun w => charge L w i j)≤
      3*P.sum (fun w => payment L w i j)+4*P.sum (fun w => repeatFee L w i j k) := by
  by_cases e : i=j ∨ i=k ∨ j=k
  · have a := P.le (fun _ h => repeated h hi hj hk e)
    have := two_bills P hi hj
    omega
  have a := P.le (fun _ h => three_payment h hi hj hk (by grind) (by grind) (by grind))
  simp only [on_three,P.mul,P.add,P.shift k hk,P.shift j hj,P.shift i hi] at a
  omega
end

/-! Summation over the same clean letter grid. -/

section
open Dotterel

def used (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  storm L v * total J (eligible L v)

def squared (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  storm L v * (total J (eligible L v))^2

theorem payment_total (L : List (Box d)) (J : List (Fin d)) (v : Window d) :
    tripleTotal J (fun i j _ => payment L v i j)=
      2*J.length^2*used L J v+2*J.length*squared L J v := by
  unfold used
  simp only [tripleTotal,payment,Jacana.tariff,total_const,scale_back,total_plus,total_scale,
    squared]
  grind

variable (P : Field L J)

/-- The fork second moment and both crossing populations are
priced jointly by the first two heavy idle moments. -/
theorem reduced_bill :
    4*P.sum (spread2 L J)+3*J.length*(P.sum (fees L J)+P.sum (wideFees L J))≤
    6*J.length^2*P.sum (used L J)+6*J.length*P.sum (squared L J)+
      4*P.sum (opensAt L J) := by
  have e : 4*P.sum (fun w => tripleTotal J (prongs L w))+
      3*P.sum (fun w => tripleTotal J (fun i j _ => charge L w i j))≤
      3*P.sum (fun w => tripleTotal J (fun i j _ => payment L w i j))+
      4*P.sum (fun w => tripleTotal J (repeatFee L w)) := by
    have a := total_le J _ _ fun i hi => total_le J _ _ fun j hj =>
      total_le J _ _ fun k hk => three_bills P hi hj hk
    simp only [total_plus,total_scale] at a
    simp only [tripleTotal,P.swap]
    exact a
  simp only [sum_prongs,charge_total,payment_total,sum_repeat L _ P.nodup,P.add,P.mul] at e
  grind

theorem joint_cost :
    4*P.sum (spread2 L J)+3*J.length*(P.sum (fees L J)+P.sum (wideFees L J))≤
    6*J.length^2*P.sum (used L J)+6*J.length*P.sum (squared L J)+
      4*(J.length*P.sum (rims L J)) := by
  have h := P.le (fun _ hv => opens_bound hv)
  rw [P.mul] at h
  change P.sum (opensAt L J)≤J.length*P.sum (rims L J) at h
  have e := reduced_bill P
  omega
end
end

end Ternary.Yelkouan
