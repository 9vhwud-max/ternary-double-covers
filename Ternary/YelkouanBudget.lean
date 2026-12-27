import Ternary.YelkouanSum

namespace Ternary.Yelkouan
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover Heron Pine Auk
open Eider Flamingo Gallinule Hornbill Skua Dotterel Hoatzin
open Jacana
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}

/-! The same restriction applies to the two-axis estimate. -/

section
def credit (L : List (Box d)) (v : Window d) (i : Fin d) :=
  storm L v * eligible L v i

theorem needed (h : Cell L J v) (ij : i≠j)
    (he : Reduced (slab L v i j)) :
    sheet i j (fun w => credit L w i) v=sheet i j (fun w => held L w i) v ∧
    sheet i j (fun w => credit L w j) v=sheet i j (fun w => held L w j) v := by
  have pay (a b : Ink) :
      let w := child (child v j b) i a
      credit L w i=held L w i ∧ credit L w j=held L w j := by
    dsimp only
    simp only [credit,eligible,held,(resample ij L v a b).1,(resample ij L v a b).2,
      storm_big h.exactCover,
      ←show slab L v i j a b=halfAt L (child (child v j b) i a) from rfl]
    by_cases h2 : 2≤slab L v i j a b
    · obtain ⟨hu,hw⟩ := he a b h2; simp [hu,hw]
    simp [big,h2]
  exact ⟨funext (fun a => funext (fun b => (pay a b).1)),
    funext (fun a => funext (fun b => (pay a b).2))⟩

theorem discounted (h : Cell L J v) (hi : i∈J) (hj : j∈J) (ij : i≠j)
    (r : Nat) (hr : 2≤r) :
    4*area (sheet i j (fun w => rim L w i*rim L w j) v)+
      (r+1)*area (sheet i j (fun w => bad L w i j) v) ≤
      area (sheet i j (fun w => arm L w i*arm L w j) v)+
      2*r*(area (sheet i j (fun w => credit L w i) v)+area (sheet i j (fun w => credit L w j) v))+
      area (sheet i j (storm L) v) := by
  have hf := cell_frame h hi hj ij
  by_cases ok : Reduced (slab L v i j)
  · obtain ⟨ha,hb⟩ := needed h ij ok
    rw [ha,hb]
    exact sheet_price h hi hj ij r hr
  have hz : area (hollow (slab L v i j))=0 := by
    apply Nat.eq_zero_of_not_pos; intro hp
    obtain ⟨a,b,he⟩ := sample2 hp
    exact ok (by_corner (is_corner hf he))
  have hc := Nat.eq_zero_of_not_pos (fun e => ok (by_cross hf e))
  have hd : area (Gallinule.debit (slab L v i j))≤area (Gallinule.cross (slab L v i j)) := by
    apply grid_le; intro a b; unfold Gallinule.debit; split <;> omega
  rw [sheet_rim ij,sheet_bad ij,hz,Nat.eq_zero_of_le_zero (Nat.le_trans hd (Nat.le_of_eq hc))]
  simp
end

/-! Sum the new two-axis price. -/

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

end Ternary.Yelkouan
