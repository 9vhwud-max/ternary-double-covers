import Ternary.DotterelPointed

namespace Ternary.Dotterel
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {α β γ : Type} {d n m r q k : Nat}
open Plover Heron Brant Cormorant

/-! Close every non-clean charge at the same assigned parent. -/

section
section
variable {L : List (Box d)} {c : Window d} {I J : List (Fin d)}

def Tainted (L : List (Box d)) (I : List (Fin d)) (i : Fin d) (c : Window d) :=
  ¬Clean L I c i ∧ ∃ x, shares I c x ∧ tick L x i=1

noncomputable def dirt (L : List (Box d)) (I : List (Fin d)) (i : Fin d) :=
  Brant.tally (fun y => test (Tainted L I i y))

theorem tainted_mono (s : I ⊆ J) (i : Fin d) (h : Tainted L I i c) : Tainted L J i c := by
  obtain ⟨no,x,hx,p⟩ := h
  exact ⟨fun g => no (fun z hz => g z (hz.restrict s)),x,hx.restrict s,p⟩

theorem dirt_symmetric (L : List (Box d)) : Symmetric (dirt L) := by
  intro u v h a
  have e (y : Window d) : Tainted L u a y=Tainted L v a y :=
    propext ⟨tainted_mono (fun i => (h i).mp) a,tainted_mono (fun i => (h i).mpr) a⟩
  simp only [dirt,e]

theorem dirt_price (L : List (Box d)) (I : List (Fin d)) (i : Fin d) :
    dirt L (i::I) i ≤ 4^(I.length+1)*Brant.tally (Brant.bill L I i) := by
  have e (y : Window d) :
      test (Tainted L (i::I) i y) ≤ sweep (i::I) (Brant.bill L I i) y := by
    by_cases h : Tainted L (i::I) i y
    · rw [yes h]
      obtain ⟨bad,x,hx,a⟩ := h
      have w := close_bill a hx.symm (fun _ m => m) bad
      exact Nat.le_trans (Nat.le_of_eq w.symm) (resample hx (Brant.bill L I i))
    rw [no h]
    exact Nat.zero_le _
  have h := census_mono 1 1 e
  rw [uniform_sweep,List.length_cons] at h
  exact h

theorem dirt_sum (h : Double L) (I : List (Fin d)) :
    total (dirs d) (fun i => dirt L (i::I) i) ≤ 3*8^(I.length+1)*mass L := by
  rw [dir_sum]
  have a := sumI_mono (dirt_price L I)
  rw [sumI_mul] at a
  have t := bill_bound h I
  have e : sumI (fun i => Brant.tally (Brant.bill L I i)) ≤ 3*2^(I.length+1)*mass L := by
    rw [Nat.pow_succ]
    grind
  exact Nat.le_trans a (by
    rw [show 8=4*2 from rfl,Nat.mul_pow]
    apply Nat.le_trans (Nat.mul_le_mul_left _ e)
    exact Nat.le_of_eq (by ac_rfl))

theorem dirt_limit (h : Double L) (n : Nat) :
    d * total (sample n (dirs d)) (fun t => total t (dirt L t)) ≤
      d^n*(3*n*8^n*mass L) := by
  cases n with
  | zero => simp [sample_empty]
  | succ n =>
    rw [symmetric_sum _ _ _ (dirt_symmetric L)]
    have z := total_le (sample n (dirs d))
      (fun t => total (dirs d) (fun i => dirt L (i::t) i))
      (fun _ => 3*8^(n+1)*mass L) (fun t ht => by
        have g := dirt_sum h t
        rw [sample_len ht] at g
        exact g)
    rw [total_const,sample_card,dir_size] at z
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ z))
    rw [Nat.pow_succ d]
    exact Nat.le_of_eq (by ac_rfl)
end

section
variable {L : List (Box d)} {c : Window d} {A : List (List (Fin d))}

/-- A threshold counts windows, not the number of marks on each window. -/
noncomputable def high (L : List (Box d)) (r : Nat) (z : Window d) :=
  test (2^r ≤ countAt L z)

noncomputable def tailCount (L : List (Box d)) (r : Nat) := Brant.tally (high L r)

theorem grid_charge (w : Rows q A) (sz : A.length=r) (big : breadth r ≤ q) :
    test (Complete (Ready L c) A) ≤
      repeatAt A.flatten * countAt L c +
      total A.flatten (fun i => test (Tainted L A.flatten i c)) +
      sweep A.flatten (high L r) c := by
  by_cases a : Complete (Ready L c) A
  · rw [yes a]
    have hq := Nat.lt_of_lt_of_le (breadth_pos r) big
    by_cases nd : A.flatten.Nodup
    · by_cases clean : ∀ i ∈ A.flatten, Clean L A.flatten c i
      · obtain ⟨z,sh,hi⟩ := clean_force w nd clean (fun t ht => (a t ht).2.1) sz big
        have b := resample sh (high L r)
        have hl : high L r z=1 := yes hi
        rw [hl] at b
        omega
      have ex : ∃ i ∈ A.flatten, ¬Clean L A.flatten c i := by
        apply Classical.byContradiction
        intro nh
        exact clean (fun i hi => Classical.byContradiction fun g => nh ⟨i,hi,g⟩)
      obtain ⟨i,hi,hh⟩ := ex
      obtain ⟨t,ht,hit⟩ := reaches w hq hi
      obtain ⟨x,sh,hx⟩ := (a t ht).2.2
      have p : Tainted L A.flatten i c := ⟨hh,x,sh.restrict (paths_axes ht),hx i hit⟩
      have b := total_at (fun j => test (Tainted L A.flatten j c)) hi
      rw [yes p] at b
      omega
    obtain ⟨t,ht⟩ := row_alive w hq
    have h := (a t ht).1
    rw [repeatAt,yes nd,Nat.one_mul]
    omega
  rw [no a]
  exact Nat.zero_le _

theorem grid_bill (L : List (Box d)) (w : Rows q A) (sz : A.length=r)
    (big : breadth r≤q) :
    Brant.tally (fun c => test (Complete (Ready L c) A)) ≤
    repeatAt A.flatten*mass L + total A.flatten (dirt L A.flatten) +
      4^(q*r)*tailCount L r := by
  have h := census_mono 1 1 (fun c => grid_charge (L:=L) (c:=c) w sz big)
  rw [census_add,census_add,census_mul,uniform_sweep,w.size,sz] at h
  exact Nat.le_trans h (by
    have e := tally_sum A.flatten (fun i y => test (Tainted L A.flatten i y))
    unfold Brant.tally at e
    rw [e]
    exact Nat.le_refl _)
end
end

/-! A single inequality for the number of high-multiplicity windows. -/

section
section
/-- A uniform integer budget for repeated indices and non-clean directions. -/
def fee (t : Nat) := t^2 + 3*t*8^t + 1

def budgetAt (t d M H : Nat) := fee t*M + 4^t*(d*H)

noncomputable def billAt (L : List (Box d)) (r : Nat) (t : List (Fin d)) (k : Nat) :=
  repeatAt t*mass L + total t (dirt L t) + 4^k*tailCount L r

variable {L : List (Box d)}

theorem total_bill (h : Double L) (t r : Nat) :
    d*total (sample t (dirs d)) (fun s => billAt L r s t) ≤
      d^t*budgetAt t d (mass L) (tailCount L r) := by
  let X := sample t (dirs d)
  unfold billAt
  rw [total_plus,total_plus,scale_back,total_const,sample_card,dir_size,
      Nat.mul_add,Nat.mul_add,← Nat.mul_assoc d (total X repeatAt)]
  have a := Nat.mul_le_mul_right (mass L) (repeat_limit t d)
  have b := dirt_limit h t
  apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add a b) (Nat.le_refl _))
  unfold budgetAt fee
  grind

theorem supply (h : Double L) (r : Nat) (big : breadth r ≤ q) :
    d*Brant.tally (arrays L r q) ≤
      d^(q*r)*budgetAt (q*r) d (mass L) (tailCount L r) := by
  apply Nat.le_trans _ (total_bill h (q*r) r)
  apply Nat.mul_le_mul_left
  rw [←flatten_sum (dirs d) (fun t => billAt L r t (q*r)) r q]
  let X := sample r (sample q (dirs d))
  let f := fun (A : List (List (Fin d))) (c : Window d) =>
    test (Complete (Ready L c) A)
  change Brant.tally (fun c => total X (fun A => f A c)) ≤ _
  rw [tally_sum X f]
  exact total_le X _ _ (fun A ha =>
    grid_bill L (sample_wide ha) (sample_len ha) big)
end

section
variable {M W T G H Z n u : Nat}

theorem clear (hd : 0<d) (h : M*d^k*W^n ≤ T*G) (b : d*G≤d^k*Z) :
    d*M*W^n ≤ T*Z := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<d^k from Nat.pow_pos hd)
  exact calc
    _ = d*(M*d^k*W^n) := by ac_rfl
    _ ≤ d*(T*G) := Nat.mul_le_mul_left _ h
    _ = T*(d*G) := by ac_rfl
    _ ≤ T*(d^k*Z) := Nat.mul_le_mul_left _ b
    _ = _ := by ac_rfl

theorem ample (h : W≤M) (hd : 0<d) (hn : 0<n) :
    d*M*W^n ≤ (2*d*M)^n*budgetAt k d M H := by
  have a : d≤(2*d)^n := by
    have e := Nat.pow_le_pow_right (by omega : 0<2*d) hn
    rw [Nat.pow_one] at e; omega
  have b : M ≤ budgetAt k d M H := by
    have e : 1 ≤ fee k := Nat.succ_pos _
    exact Nat.le_trans (by simpa using Nat.mul_le_mul_right M e)
      (Nat.le_add_right (fee k*M) _)
  rw [Nat.mul_pow]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : d*M*W^n = d*W^n*M))
    (Nat.mul_le_mul (Nat.mul_le_mul a (Nat.pow_le_pow_left h n)) b)

/-- The power is allowed to depend on the desired mark threshold, not on d. -/
def power (r q : Nat) := 2*(r*q^r)

theorem power_pos (hr : 0<r) (hq : 0<q) : 0<power r q :=
  Nat.mul_pos (by decide) (Nat.mul_pos hr (Nat.pow_pos hq))

theorem mass_positive {L : List (Box d)} (h : Double L) (hd : 0<d) : 0<mass L := by
  have e := Brant.balance h hd
  have hm : mass L=2^d*L.length := pure_count L
  rw [←hm] at e
  by_cases z : mass L=0
  · simp [z] at e
  omega

/-- Unconditional tail inequality, for every threshold and sufficient width. -/
theorem tradeoff {L : List (Box d)} (h : Double L) (hd : 0<d)
    (hr : 0<r) (big : breadth r ≤ q) :
    d*mass L*(4^d)^(power r q) ≤
      (2*d*mass L)^(power r q)*budgetAt (q*r) d (mass L) (tailCount L r) := by
  have hq := Nat.lt_of_lt_of_le (breadth_pos r) big
  rcases Nat.lt_or_ge (mass L) (4^d) with a|a
  · exact clear hd (demand h hd (mass_positive h hd) a hr hq) (supply h r big)
  exact ample a hd (power_pos hr hq)
end
end

end Ternary.Dotterel
