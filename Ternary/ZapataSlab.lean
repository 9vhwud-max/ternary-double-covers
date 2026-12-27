import Ternary.ZapataFork

namespace Ternary.Zapata
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover Heron Pine Auk
open Eider Flamingo Gallinule Hornbill Skua Dotterel Hoatzin
open Jacana
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}

/-! Retain the light-point restriction when using the lower price. -/

section
variable {p : Map2} {F : Map3}

def rates (p : Map2) : Map2 := fun a b =>
  big (p a b) * tariff (cut (p a b) (vert p b) * Yelkouan.litLine (fun x => p x b))
    (cut (p a b) (horiz p a) * Yelkouan.litLine (p a))

theorem same_rates (h : Yelkouan.Reduced p) : rates p=purse p := by
  funext a b
  by_cases he : 2≤p a b
  · obtain ⟨hx,hy⟩ := h a b he
    simp only [rates,hx,hy,Nat.mul_one,purse]
  simp [rates,purse,big,he]

theorem pay_page (h : Frame p) : spent p≤area (rates p) := by
  by_cases he : 0<area (Gallinule.cross p)
  · rw [same_rates (Yelkouan.by_cross h he)]
    exact page_bill h
  have hd : area (Gallinule.debit p)≤area (Gallinule.cross p) := by
    apply grid_le; intro a b; unfold Gallinule.debit; split <;> omega
  have hg : area (extraDebit p)≤area (Gallinule.debit p) := by
    apply grid_le; intro a b; unfold extraDebit; split <;> omega
  unfold Jacana.spent; omega

theorem pooled (s : Stack F) :
    4*countForks F+sum3 (fun t => spent (pageZ F t))≤
    sum3 (fun t => area (rates (pageZ F t))) := by
  by_cases hn : 0<countForks F
  · obtain ⟨x,y,h⟩ := fork_present hn
    have he (t) := same_rates (Yelkouan.by_corner (h t))
    simp only [he]
    exact triple_bill s
  have he : countForks F=0 := by omega
  rw [he,Nat.mul_zero,Nat.zero_add]
  exact ternary_le (fun a => pay_page (s.top a))


def rebate (p : Map2) : Map2 := fun a b =>
  big (p a b) * (cut (p a b) (vert p b) * Yelkouan.litLine (fun t => p t b))

theorem same_rebate (h : Yelkouan.Reduced p) : rebate p=bank p := by
  funext a b
  by_cases he : 2≤p a b
  · simp only [rebate,(h a b he).1,Nat.mul_one,bank]
  simp [rebate,bank,big,he]

theorem pay_pair (h : Frame p) (r : Nat) (hr : 2≤r) :
    4*area (hollow p)+(r+1)*area (Gallinule.debit p) ≤ area (Gallinule.cross p)+
      2*r*(area (rebate p)+area (rebate (mirror p)))+loads p := by
  by_cases he : Yelkouan.Reduced p
  · rw [same_rebate he,same_rebate (mirror_ready he)]
    exact pair_bill h r hr
  have hz : area (hollow p)=0 := by
    apply Nat.eq_zero_of_not_pos; intro hp
    obtain ⟨a,b,hb⟩ := sample2 hp
    exact he (Yelkouan.by_corner (is_corner h hb))
  have hc := Nat.eq_zero_of_not_pos (fun e => he (Yelkouan.by_cross h e))
  have hd : area (Gallinule.debit p)≤area (Gallinule.cross p) := by
    apply grid_le; intro a b; unfold Gallinule.debit; split <;> omega
  rw [hz,Nat.eq_zero_of_le_zero (Nat.le_trans hd (Nat.le_of_eq hc))]
  simp
end

/-! Compute both moments on the same actual slab. -/

section
def eligible (L : List (Box d)) (v : Window d) (i : Fin d) :=
  cut (halfAt L v) (loadAt L v i) * Yelkouan.litLine (fun a => halfAt L (child v i a))

def payment (L : List (Box d)) (v : Window d) (i j : Fin d) :=
  storm L v*tariff (eligible L v i) (eligible L v j)

theorem sheet_payment (h : Cell L J v) (ij : i≠j) :
    sheet i j (fun w => payment L w i j) v=rates (slab L v i j) := by
  funext a b
  rw [sheet,payment,eligible,eligible,(Yelkouan.resample ij L v a b).1,(Yelkouan.resample ij L v a b).2,storm_big h.exactCover,
    (sheet_load ij _ _ a b).1,(sheet_load ij _ _ a b).2]
  rfl

theorem page_payment (h : Cell L J v) (hi : i∈J) (hj : j∈J) (ij : i≠j) :
    area (sheet i j (fun w => charge L w i j) v)≤
      area (sheet i j (fun w => payment L w i j) v) := by
  rw [sheet_charge ij,sheet_payment h ij]
  exact pay_page (cell_frame h hi hj ij)

theorem three_payment (h : Cell L J v) (hi : i∈J) (hj : j∈J) (hk : k∈J)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    4*sumOn i j k (fun w => prongs L w i j k) v+
    3*sumOn i j k (fun w => charge L w i j) v≤
      3*sumOn i j k (fun w => payment L w i j) v := by
  have a : sumOn i j k (fun w => prongs L w i j k) v=3*countForks (half L v i j k) :=
    (marking_tile v ij ik jk).directions L
  have b : sumOn i j k (fun w => charge L w i j) v=
      sum3 (fun c => spent (pageZ (half L v i j k) c)) := by
    unfold sumOn volume3
    apply congrArg sum3
    funext c
    exact sheet_charge ij (child v k c) L
  have c : sumOn i j k (fun w => payment L w i j) v=sum3 (fun t => area (rates (pageZ (half L v i j k) t))) := by
    unfold sumOn volume3
    apply congrArg sum3
    funext t
    exact congrArg area (sheet_payment (h.move hk t) ij)
  rw [a,b,c,Nat.mul_left_comm 4 3,←Nat.mul_add]
  exact Nat.mul_le_mul_left 3 (pooled (h.real hi hj hk ij ik jk).stack)


def credit (L : List (Box d)) (v : Window d) (i : Fin d) :=
  storm L v * eligible L v i

theorem sheet_rebate (h : Cell L J v) (ij : i≠j) :
    sheet i j (fun w => credit L w i) v=rebate (slab L v i j) := by
  funext a b
  rw [sheet,credit,eligible,storm_big h.exactCover,(sheet_load ij v L a b).1,
      (Yelkouan.resample ij L v a b).1]
  rfl

theorem discounted (h : Cell L J v) (hi : i∈J) (hj : j∈J) (ij : i≠j)
    (r : Nat) (hr : 2≤r) :
    4*area (sheet i j (fun w => rim L w i*rim L w j) v)+
      (r+1)*area (sheet i j (fun w => bad L w i j) v) ≤
      area (sheet i j (fun w => arm L w i*arm L w j) v)+
      2*r*(area (sheet i j (fun w => credit L w i) v)+area (sheet i j (fun w => credit L w j) v))+
      area (sheet i j (storm L) v) := by
  have t : sheet i j (storm L) v = fun a b => big (slab L v i j a b) :=
    funext fun _ => funext fun _ => storm_big h.exactCover _
  have m : slab L v j i=mirror (slab L v i j) := slab_symm L v ij.symm
  rw [sheet_rim ij,sheet_bad ij,sheet_arm ij,sheet_rebate h ij,sheet_back ij,
    sheet_rebate h ij.symm,m,t]
  exact pay_pair (cell_frame h hi hj ij) r hr
end

end Ternary.Zapata
