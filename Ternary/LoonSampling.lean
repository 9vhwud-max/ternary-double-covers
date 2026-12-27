import Ternary.LoonInvoices

namespace Ternary.Loon
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v c : Window d} {I : List (Fin d)}
open Plover Pine
open Zosterops (orderRate rankRate fixedRate tune)
variable {U : Weight d} {P Q A B F : Nat}

/-! Compare prices unless the panel contains an erased position. -/

section
variable {V : Register d}

/-- The only property of the clean-grid argument used in the deletion step. -/
def PanelRate (L : List (Box d)) (A B F : Nat) : Prop :=
  ∀ (P : Nat) {Q : Nat}, 0<Q → ∀ {I : List (Fin d)}, I.Nodup → ∀ c,
    A * panel P Q I c (meter L I) ≤
      B * panel P Q I c (priceAt L I) + F * panel P Q I c (countAt L)

theorem local_rate {a E D : Nat} (pr : Kiskadee.Local A B D E)
    (h : Double L) (ha : 1≤a) :
    PanelRate L (Kiskadee.direct A a) (Kiskadee.linear B D a) (Kiskadee.residual D E a) := by
  intro P Q hq I hi c
  exact Kiskadee.point_panel pr P hq h ha hi c

theorem blind (L : List (Box d)) (I : List (Fin d)) (v : Window d) :
    meter L I v ≤ 2*I.length := by
  have hg := total_le (core L I v) (live L v) (fun _ => 1) (fun i _ => live_bit L v i)
  rw [total_const,Nat.one_mul] at hg
  have ht : (core L I v).length ≤ I.length := List.length_filter_le _ _
  unfold meter
  omega

theorem local_panel (pr : PanelRate L A B F) (g : Pays L V U)
    (P : Nat) (hq : 0<Q) (hi : I.Nodup) (c : Window d) :
    A*panel P Q I c (meter L I) ≤
      B*panel P Q I c (price V I) + F*panel P Q I c (mass V) +
      2*A*I.length*panel P Q I c (near U I) := by
  by_cases he : ∃ w, shares I c w ∧ 0 < U w
  · obtain ⟨w,hw,hp⟩ := he
    have ht : panel P Q I c (meter L I) ≤ 2*I.length*panel P Q I c (near U I) := by
      rw [←panel_mul]
      apply panel_le
      intro v hv
      rw [noticed (hv.symm.trans hw) hp,Nat.mul_one]
      exact blind L I v
    have := Nat.mul_le_mul_left A ht
    grind
  have h0 (v : Window d) (hv : shares I c v) : U v = 0 := by
    apply Classical.byContradiction
    intro h
    exact he ⟨v,hv,by omega⟩
  have hr := panel_le P Q I c (fun v hv => g.axis I v (h0 v hv))
  have hm := panel_le P Q I c (fun v hv => g.full v (h0 v hv))
  exact Nat.le_trans (pr P hq hi c) (Nat.le_trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ hr) (Nat.mul_le_mul_left _ hm)) (Nat.le_add_right _ _))

theorem toll_panel (pr : PanelRate L A B F) (g : Pays L V U)
    (P : Nat) (hq : 0<Q) (hi : I.Nodup) :
    A*census P Q (meter L I) ≤
      B*census P Q (price V I) + F*census P Q (mass V) +
      2*A*I.length*census P Q (near U I) := by
  have ht := census_mono 1 1 (local_panel pr g P hq hi)
  simp only [census_mul,census_add,panels P Q hi] at ht
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4^I.length from Nat.pow_pos (by decide))
  grind

theorem length_bill (n : Nat) : n*5^n ≤ 11^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := Nat.pow_le_pow_left (show 5≤11 by decide) n
    rw [Nat.pow_succ,Nat.pow_succ]
    grind

theorem line_bill (h : Double L) (pr : PanelRate L A B F) (g : Pays L V U)
    (hz : 0<Q) (hq : Q≤P) (hp : P≤2*Q) (hi : I.Nodup) :
    orderRate A Q * census P Q (orders L I) ≤
      rankRate B P * census P Q (price V I) +
        fixedRate F P * census P Q (mass V) +
        orderRate A Q * census P Q (fails L I) +
        (orderRate A Q * census P Q U) * 11^I.length := by
  have he := Nat.mul_le_mul_left I.length (near_bound U I hz hq hp)
  have hw : I.length*census P Q (near U I) ≤ 11^I.length*census P Q U := by
    have := Nat.mul_le_mul_right (census P Q U) (length_bill I.length)
    grind
  have hu := Nat.mul_le_mul (show P*2*A≤6*A*Q by
    have := Nat.mul_le_mul_right A hp
    grind) hw
  have := Nat.mul_le_mul_left A (invoice h P Q I)
  have := Nat.mul_le_mul_left P (toll_panel pr g P hz hi)
  unfold orderRate rankRate fixedRate
  grind
end

/-! Average the two distinct error terms over coordinate sets. -/

section
variable {V : Register d} (r : Nat)

theorem collected (h : Double L) (pr : PanelRate L A B F) (g : Pays L V U)
    (hz : 0<Q) (hq : Q≤P) (hp : P≤2*Q) :
    orderRate A Q * (coin r d d * census P Q (fun v => sumI (ask L v))) ≤
      rankRate B P * (coin r d d * census P Q (depth V)) +
        fixedRate F P * ((r+d) * (urn r d d * census P Q (mass V))) +
        orderRate A Q * (r*(5*r+d)^d*census P Q (posted V U)) +
        orderRate A Q * ((r+d)*(11*r+d)^d*census P Q U) := by
  have hb := draw_le r d (no_repeat d) (fun I _ hn => line_bill h pr g hz hq hp hn)
  rw [draw_plus,draw_plus,draw_plus,draw_mul,draw_mul,
    draw_const,draw_mul,draw_mul,draw_power] at hb
  rw [←average_orders r d L,←mean_price r d V]
  have hf := Nat.mul_le_mul_left (orderRate A Q) (mean_losses r d g hz hq hp)
  have ht := Nat.mul_le_mul_left (r+d) hb
  rw [axes_size] at ht
  unfold avg at *
  unfold urn
  grind

def expansion (r : Nat) := 9^(5*r)

theorem expand_small {d : Nat} (hd : 0<d) :
    (5*r+d)^d ≤ bulk r * urn r d d := by
  unfold bulk urn
  rw [show 5*r+d=r+d+2*(2*r) by omega]
  exact inflate_steps _ _ _ (by omega) (by omega)

theorem expand_big {d : Nat} (hd : 0<d) :
    (11*r+d)^d ≤ expansion r * urn r d d := by
  unfold expansion urn
  rw [show 11*r+d=r+d+2*(5*r) by omega]
  exact inflate_steps _ _ _ (by omega) (by omega)

theorem paid (h : Double L) (pr : PanelRate L A B F) (g : Pays L V U)
    (hz : 0<Q) (hq : Q≤P) (hp : P≤2*Q) (hd : 0<d) :
    2*orderRate A Q*r*(P+3*Q)^d ≤
      2*rankRate B P*r*census P Q (depth V) +
      (2*fixedRate F P*(r+d) + orderRate A Q*r*(2*bulk r+1))*census P Q (mass V) +
      2*orderRate A Q*(r*(2*bulk r+1)+(r+d)*expansion r)*census P Q U := by
  have h1 := Nat.mul_le_mul_left 2 (collected r h pr g hz hq hp)
  have h2 := Nat.mul_le_mul_left (orderRate A Q * coin r d d) (demand h g P Q)
  have h3 := Nat.mul_le_mul_left (2*orderRate A Q*r*census P Q (posted V U)) (expand_small r hd)
  have h4 := Nat.mul_le_mul_left (2*orderRate A Q*(r+d)*census P Q U) (expand_big r hd)
  apply Nat.le_of_mul_le_mul_left _
    (show 0 < urn r d d from Nat.pow_pos (show 0 < r+d by omega))
  unfold coin at h1 h2
  have he : census P Q (posted V U) = census P Q (mass V)+2*census P Q U := by
    unfold posted; rw [census_add,census_mul]
  rw [he] at h2
  have ha := Nat.mul_le_mul_left (2*orderRate A Q*r*bulk r*urn r d d) (Nat.le_of_eq he)
  grind
end

end Ternary.Loon
