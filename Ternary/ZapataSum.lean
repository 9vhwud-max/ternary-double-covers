import Ternary.ZapataSlab

namespace Ternary.Zapata
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover Heron Pine Auk
open Eider Flamingo Gallinule Hornbill Skua Dotterel Hoatzin
open Jacana
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}

/-! Two transfer estimates with the stricter payments. -/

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


section
def reducedCost (L : List (Box d)) (r : Nat) (w : Window d) (i j : Fin d) :=
  arm L w i*arm L w j+2*r*(credit L w i+credit L w j)+storm L w+4*chip L w i j

variable (P : Field L J)

theorem pair_price (hi : i∈J) (hj : j∈J) (r : Nat) (hr : 2≤r) :
    P.sum (fun w => owed L r w i j)≤P.sum (fun w => reducedCost L r w i j) := by
  by_cases ij : i=j
  · subst j
    apply P.le
    intro w _
    have b := Nat.mul_le_mul_left (rim L w i) (rim_bound L w i)
    simp only [Gallinule.owed,reducedCost,chip,bad,ite_true,Nat.mul_zero,Nat.add_zero]
    omega
  have e := P.le fun v h => discounted h hi hj ij r hr
  simp only [sheet_area,P.add,P.mul,P.shift j hj,P.shift i hi] at e
  unfold Gallinule.owed reducedCost
  simp only [P.add,P.mul]
  have payment (x y a b c d t : Nat)
      (q : 4*(3*(3*x))+(r+1)*(3*(3*y))≤3*(3*a)+
        2*r*(3*(3*b)+3*(3*c))+3*(3*d)) :
      4*x+(r+1)*y≤a+2*r*(b+c)+d+4*t := by grind
  exact payment _ _ _ _ _ _ _ e

theorem sum_reducedCost (L : List (Box d)) (r : Nat) (w : Window d) (hj : J.Nodup) :
    total J (fun i => total J (reducedCost L r w i)) =
      rays L J w^2+4*r*J.length*used L J w+J.length^2*storm L w+4*rims L J w := by
  unfold reducedCost
  simp only [credit,total_plus,total_const,total_scale,scale_back,
    sum_chip L w hj,rays,used]
  grind

/-- Joint pricing on a clean grid. The same heavy point need not be
paid twice for simultaneous vacancies and swollen crossings. -/
theorem pair_pool (r : Nat) (hr : 2≤r) :
    4*P.sum (fun w => rims L J w^2)+(r+1)*P.sum (fees L J) ≤
    P.sum (fun w => rays L J w^2)+4*r*J.length*P.sum (used L J)+
      J.length^2*P.sum (storm L)+4*P.sum (rims L J) := by
  have bound : P.sum (fun w => total J (fun i => total J (owed L r w i))) ≤
      P.sum (fun w => total J (fun i => total J (reducedCost L r w i))) := by
    simp only [P.swap]
    exact total_le J _ _ fun i hi => total_le J _ _ fun j hj => pair_price P hi hj r hr
  simpa only [sum_owed,sum_reducedCost L r _ P.nodup,P.add,P.mul] using bound


end
end

end Ternary.Zapata
