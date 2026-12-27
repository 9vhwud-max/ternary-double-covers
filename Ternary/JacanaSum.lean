import Ternary.JacanaFork

namespace Ternary.Jacana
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

/-! Paying for ordered triples, with repetitions. -/

section
def fluence (L : List (Box d)) (v : Window d) (i j : Fin d) :=
  storm L v*tariff (off L v i) (off L v j)

noncomputable def charge (L : List (Box d)) (v : Window d) (i j : Fin d) :=
  bad L v i j+large L v i j

theorem sheet_large (ij : i≠j) (v : Window d) (L : List (Box d)) :
    sheet i j (fun w => large L w i j) v=extraDebit (slab L v i j) := by
  funext a b
  have e := congrFun (congrFun (sheet_bad ij v L) a) b
  rw [sheet] at e
  rw [sheet,large,size_other _ _ ij,size_step,e,extraDebit]
  rfl

theorem sheet_charge (ij : i≠j) (v : Window d) (L : List (Box d)) :
    area (sheet i j (fun w => charge L w i j) v)=spent (slab L v i j) := by
  rw [spent,←sheet_bad ij,←sheet_large ij,←area_add]
  rfl

theorem sheet_fluence (h : Cell L J v) (hi : i∈J) (hj : j∈J) (ij : i≠j) :
    sheet i j (fun w => fluence L w i j) v=deposit (slab L v i j) := by
  funext a b
  have p := (h.move hj b).move hi a
  rw [sheet,fluence,storm_big h.exactCover,off,off,p.parity hi,p.parity hj,
    (sheet_load ij _ _ a b).1,(sheet_load ij _ _ a b).2]
  rfl

theorem sheet_balance (h : Cell L J v) (hi : i∈J) (hj : j∈J) (ij : i≠j) :
    area (sheet i j (fun w => charge L w i j) v)≤
      area (sheet i j (fun w => fluence L w i j) v) := by
  rw [sheet_charge ij,sheet_fluence h hi hj ij]
  exact total_charge (cell_frame h hi hj ij)

theorem triple_balance (h : Cell L J v) (hi : i∈J) (hj : j∈J) (hk : k∈J)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    4*sumOn i j k (fun w => prongs L w i j k) v+
    3*sumOn i j k (fun w => charge L w i j) v≤
      3*sumOn i j k (fun w => fluence L w i j) v := by
  have a : sumOn i j k (fun w => prongs L w i j k) v=3*countForks (half L v i j k) :=
    (marking_tile v ij ik jk).directions L
  have b : sumOn i j k (fun w => charge L w i j) v=
      sum3 (fun c => spent (pageZ (half L v i j k) c)) := by
    unfold sumOn volume3
    apply congrArg sum3
    funext c
    exact sheet_charge ij (child v k c) L
  have c : sumOn i j k (fun w => fluence L w i j) v=fund (half L v i j k) := by
    unfold sumOn volume3 fund
    apply congrArg sum3
    funext t
    exact congrArg area (sheet_fluence (h.move hk t) hi hj ij)
  rw [a,b,c,Nat.mul_left_comm 4 3,←Nat.mul_add]
  exact Nat.mul_le_mul_left 3 (combination (h.real hi hj hk ij ik jk).stack)

variable (P : Field L J)

theorem two_prices (hi : i∈J) (hj : j∈J) :
    P.sum (fun w => charge L w i j)≤P.sum (fun w => fluence L w i j) := by
  by_cases ij : i=j
  · subst j
    apply P.le
    intro w _
    simp [charge,large,bad]
  have q := P.le (fun _ h => sheet_balance h hi hj ij)
  simp only [sheet_area,P.shift j hj,P.shift i hi] at q
  omega

theorem three_prices (hi : i∈J) (hj : j∈J) (hk : k∈J) :
    4*P.sum (fun w => prongs L w i j k)+3*P.sum (fun w => charge L w i j)≤
      3*P.sum (fun w => fluence L w i j)+4*P.sum (fun w => repeatFee L w i j k) := by
  by_cases e : i=j ∨ i=k ∨ j=k
  · have a := P.le (fun _ h => repeated h hi hj hk e)
    have := two_prices P hi hj
    omega
  have a := P.le (fun _ h => triple_balance h hi hj hk (by grind) (by grind) (by grind))
  simp only [on_three,P.mul,P.add,P.shift k hk,P.shift j hj,P.shift i hi] at a
  omega
end

/-! Summation over the same clean letter grid. -/

section
open Dotterel

theorem fluence_total (L : List (Box d)) (J : List (Fin d)) (v : Window d) :
    tripleTotal J (fun i j _ => fluence L v i j)=
      2*J.length^2*account L J v+2*J.length*offSquare L J v := by
  unfold account held
  simp only [tripleTotal,fluence,tariff,total_const,scale_back,total_plus,total_scale,
    offSquare]
  grind

theorem charge_total (L : List (Box d)) (J : List (Fin d)) (v : Window d) :
    tripleTotal J (fun i j _ => charge L v i j)=
      J.length*(fees L J v+wideFees L J v) := by
  simp only [tripleTotal,charge,total_const,scale_back,total_plus,fees,wideFees]
  grind

variable (P : Field L J)

/-- The fork second moment and both crossing populations are
priced jointly by the first two heavy idle moments. -/
theorem same_budget :
    4*P.sum (spread2 L J)+3*J.length*(P.sum (fees L J)+P.sum (wideFees L J))≤
    6*J.length^2*P.sum (account L J)+6*J.length*P.sum (offSquare L J)+
      4*P.sum (opensAt L J) := by
  have e : 4*P.sum (fun w => tripleTotal J (prongs L w))+
      3*P.sum (fun w => tripleTotal J (fun i j _ => charge L w i j))≤
      3*P.sum (fun w => tripleTotal J (fun i j _ => fluence L w i j))+
      4*P.sum (fun w => tripleTotal J (repeatFee L w)) := by
    have a := total_le J _ _ fun i hi => total_le J _ _ fun j hj =>
      total_le J _ _ fun k hk => three_prices P hi hj hk
    simp only [total_plus,total_scale] at a
    simp only [tripleTotal,P.swap]
    exact a
  simp only [sum_prongs,charge_total,fluence_total,sum_repeat L _ P.nodup,P.add,P.mul] at e
  grind

theorem relaxed :
    4*P.sum (spread2 L J)+3*J.length*(P.sum (fees L J)+P.sum (wideFees L J))≤
    6*J.length^2*P.sum (account L J)+6*J.length*P.sum (offSquare L J)+
      4*(J.length*P.sum (rims L J)) := by
  have h := P.le (fun _ hv => opens_bound hv)
  rw [P.mul] at h
  change P.sum (opensAt L J)≤J.length*P.sum (rims L J) at h
  have e := same_budget P
  omega
end

end Ternary.Jacana
