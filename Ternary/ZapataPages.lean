import Ternary.YelkouanCost

namespace Ternary.Zapata
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover Heron Pine Auk
open Eider Flamingo Gallinule Hornbill Skua Dotterel Hoatzin
open Jacana
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}

/-! On a long even line containing a one, a three can take over a payment. -/

section
variable {p : Map2} {a b : Ink}

/-- A two on a line of sum above four is not available for payment. -/
def cut (n e : Nat) := if n=2 ∧ 4<e then 0 else idle e

def bank (p : Map2) : Map2 := fun a b => big (p a b)*cut (p a b) (vert p b)

def purse (p : Map2) : Map2 := fun a b =>
  big (p a b)*Jacana.tariff (cut (p a b) (vert p b)) (cut (p a b) (horiz p a))

theorem small_cut {n e : Nat} (h : e≤5) : cut n e=idle e := by
  unfold cut; split
  · rename_i hp; rw [show e=5 by omega]; decide
  rfl

theorem small_bank (h : Frame p) (hm : mass2 p≤5) : bank p=Gallinule.reserve p := by
  funext a b
  rw [bank,small_cut (Nat.le_trans (h.col b) hm)]
  rfl

theorem small_purse (h : Frame p) (hm : mass2 p≤5) : purse p=deposit p := by
  funext a b
  rw [purse,small_cut (Nat.le_trans (h.col b) hm),small_cut (Nat.le_trans (h.row a) hm)]
  rfl

theorem two_banks (p : Map2) :
    area (bank p)+area (bank (mirror p))≤area (purse p) := by
  rw [←mirror_area (bank (mirror p)),←area_add]
  apply grid_le; intro a b
  unfold purse bank mirror
  change _+big (p a b)*cut (p a b) (horiz p a) ≤ _
  rw [←Nat.mul_add]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem mirror_purse (p : Map2) : area (purse (mirror p))=area (purse p) := by
  rw [←mirror_area (purse p)]
  apply congrArg area
  funext a b
  change big (p b a)*Jacana.tariff (cut (p b a) (horiz p b)) (cut (p b a) (vert p a))=
    big (p b a)*Jacana.tariff (cut (p b a) (vert p a)) (cut (p b a) (horiz p b))
  unfold Jacana.tariff
  rw [Nat.add_comm (cut _ (horiz p b)),Nat.mul_comm (cut _ (horiz p b))]

theorem greater (f : Ink → Nat) (h : Yelkouan.litLine f=1) (hs : 6≤sum3 f) :
    ∃ t, 3≤f t := by
  obtain ⟨t,ht⟩ := Yelkouan.lit_iff.mp h
  apply Classical.byContradiction
  intro neg
  have hx (u) : f u≤2 := Nat.le_of_not_gt (fun he => neg ⟨u,he⟩)
  have := upper3 f hx t
  omega

theorem pay_column (hr : Yelkouan.Reduced p)
    (he : 2≤p a b) (hb : vert p b%2=0) :
    ∃ t, bank p t b=1 := by
  by_cases hc : p a b=2 ∧ 4<vert p b
  · obtain ⟨t,ht⟩ := greater _ (hr a b he).1
      (show 6≤vert p b by omega)
    exact ⟨t,by simp [bank,big_eq (show 2≤p t b by omega),cut,
      show p t b≠2 by omega,idle,hb]⟩
  exact ⟨a,by simp [bank,big_eq he,cut,hc,idle,hb]⟩

theorem retain (hr : Yelkouan.Reduced p)
    (hs : 0<area (Gallinule.reserve p)) : 0<area (bank p) := by
  obtain ⟨a,b,hb⟩ := sample2 hs
  simp only [Gallinule.reserve,big,idle] at hb
  have hi : 2≤p a b ∧ vert p b%2=0 := by split at hb <;> simp_all <;> omega
  obtain ⟨t,ht⟩ := pay_column hr hi.1 hi.2
  have := grid_one (bank p) t b
  omega

theorem mirror_ready (hr : Yelkouan.Reduced p) : Yelkouan.Reduced (mirror p) :=
  fun a b h => ⟨(hr b a h).2,(hr b a h).1⟩
end

/-! Reduced payments for crossings and corners. -/

section
variable {p : Map2}

theorem both (h : Frame p) (m : 6≤mass2 p)
    (he : 0<area (Gallinule.cross p)) :
    area (Gallinule.cross p)≤1 ∧ 0<area (bank p) ∧ 0<area (bank (mirror p)) := by
  obtain ⟨x,y,hxy⟩ := sample2 he
  have hr : horiz p x=3 ∧ vert p y=3 := by
    unfold Gallinule.cross at hxy; split at hxy <;> first | assumption | omega
  have a := debit_cross h (by omega)
  have b := debit_cross (mirror_frame h) (by rw [mass_mirror]; omega)
  rw [mirror_cross] at b
  have g := Yelkouan.by_cross h he
  exact ⟨at_most_one h m hr.1 hr.2,retain g (by omega),retain (mirror_ready g) (by omega)⟩

theorem page_bill (h : Frame p) :
    Jacana.spent p≤area (purse p) := by
  by_cases hm : mass2 p≤5
  · rw [small_purse h hm]; exact total_charge h
  have hg : area (Gallinule.debit p)≤area (Gallinule.cross p) := by
    apply grid_le; intro a b; unfold Gallinule.debit; split <;> omega
  have hb : area (extraDebit p)≤area (Gallinule.debit p) := by
    apply grid_le; intro a b; unfold extraDebit; split <;> omega
  unfold Jacana.spent
  by_cases he : 0<area (Gallinule.cross p)
  · obtain ⟨h1,h2,h3⟩ := both h (by omega) he
    have := two_banks p; omega
  omega

theorem pair_bill (h : Frame p) (r : Nat) (hr : 2≤r) :
    4*area (hollow p)+(r+1)*area (Gallinule.debit p) ≤ area (Gallinule.cross p)+
      2*r*(area (bank p)+area (bank (mirror p)))+loads p := by
  by_cases hm : mass2 p≤5
  · rw [small_bank h hm,small_bank (mirror_frame h) (by rw [mass_mirror]; omega)]
    exact planar h r hr
  have hh : area (hollow p)≤1 := by
    apply Nat.le_of_not_gt; intro e
    have := (two_holes h e).2.1; omega
  have e : Gallinule.debit p=Gallinule.cross p := by
    funext a b; exact ite_eq_left (by have := h.even; omega)
  rw [e,Nat.add_mul,Nat.one_mul]
  let s := area (bank p)+area (bank (mirror p))
  have cost : 4*s≤2*r*s := Nat.mul_le_mul_right _ (by omega)
  unfold s at cost
  by_cases hc : 0<area (hollow p)
  · obtain ⟨a,b,hb⟩ := sample2 hc
    have hs := is_corner h hb
    have g := Yelkouan.by_corner hs
    have t := hollow_paid h (by omega) hs
    rw [no_cross h (by omega) hs,Nat.mul_zero]
    by_cases he : 0<area (Gallinule.reserve p)
    · have := retain g he; omega
    by_cases hf : 0<area (Gallinule.reserve (mirror p))
    · have := retain (mirror_ready g) hf; omega
    omega
  by_cases he : 0<area (Gallinule.cross p)
  · obtain ⟨h1,h2,h3⟩ := both h (by omega) he
    have q := Nat.mul_le_mul_left r (show area (Gallinule.cross p)≤
        2*(area (bank p)+area (bank (mirror p))) by omega)
    rw [←Nat.mul_assoc,Nat.mul_comm r 2] at q
    omega
  rw [show area (Gallinule.cross p)=0 by omega,Nat.mul_zero]
  omega
end

end Ternary.Zapata
