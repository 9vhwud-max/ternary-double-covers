import Ternary.LoonExposure

namespace Ternary.Loon
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v c : Window d} {I : List (Fin d)}
open Plover Pine
open Zosterops (orderRate rankRate fixedRate tune)
variable {U : Weight d} {P Q A B F : Nat}

/-! Tilt back to the number of boxes needed off an exceptional set. -/

section
variable {R : List (Box d)}
def ledger (R : List (Box d)) : Register d := units R
def CoversAway (L R : List (Box d)) (U : Weight d) :=
  ∀ v, U v=0 → units L v = units R v

theorem pays_of_away (g : CoversAway L R U) : Pays L (ledger R) U := by
  constructor
  · intro v hv
    unfold countAt mass ledger
    rw [g v hv]; exact Nat.le_refl _
  · intro I v hv
    unfold priceAt price ledger
    rw [g v hv]; exact Nat.le_refl _

theorem trim (h : Double L) (pr : PanelRate L A B F) (g : Pays L (ledger R) U)
    (hf : 0<F) (hd : 4≤d) :
    12*A*4^d ≤ ((B+1)*d+Zosterops.correction A B F)*(2^d*R.length) +
      81*extra A (tune F)*d*census 1 1 U := by
  let r := tune F
  have hr : 0<r := positive hf
  have hd0 : 0<d := by omega
  have hp := paid r h pr g (P:=d+4) (Q:=d) hd0 (by omega) (by omega) hd0
  have he : (d+4+3*d)^d = 2^d * blockMass d := by
    rw [blockMass,←Nat.mul_pow]
    congr 1; omega
  rw [he,show depth (ledger R)=(fun v => total (units R v) pairs) from rfl,
    show mass (ledger R)=countAt R from rfl] at hp
  have hm := Nat.mul_le_mul_left
    (2*fixedRate F (d+4)*(r+d) + orderRate A d*r*(2*bulk r+1)) (mass_bound R)
  have hk := Nat.mul_le_mul_left (rankRate B (d+4)*r) (rank_bound R)
  have he' : (d+4)*(r+d) ≤ d*(d+2*r+4) := by
    have := Nat.mul_le_mul_right r hd
    grind
  have ht := Nat.mul_le_mul_right (r*blockMass d*R.length) he'
  have hs : 12*A*d*r*2^d*blockMass d ≤
      d*r*blockMass d*((B+1)*d+Zosterops.correction A B F)*R.length +
      d*(12*A*(r*(2*bulk r+1)+(r+d)*expansion r))*census (d+4) d U := by
    unfold orderRate rankRate fixedRate at *
    unfold Zosterops.correction
    change _ ≤ d*r*blockMass d*((B+1)*d+
      (4*(B+1)+2*r+18*A*(2*bulk r+1)))*R.length + _
    have heq : r=6*F := rfl
    have hi : 12*A*d*r*2^d*blockMass d ≤
        (B*(d+4)*r*d+6*F*(d+4)*(r+d)+18*A*d*r*(2*bulk r+1))*blockMass d*R.length +
        d*(12*A*(r*(2*bulk r+1)+(r+d)*expansion r))*census (d+4) d U := by grind
    rw [←heq] at hi
    grind
  have hw := Nat.mul_le_mul (extra_bill (A:=A) hr hd0) (erase_weight U hd0)
  have hz := Nat.mul_le_mul_left (2^d) hs
  have hu := Nat.mul_le_mul_left d hw
  apply Nat.le_of_mul_le_mul_left _ (show 0<d*r*blockMass d from
    Nat.mul_pos (Nat.mul_pos hd0 hr) (Nat.pow_pos (by omega)))
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]]
  change _ ≤ d*r*blockMass d *
    (((B+1)*d+Zosterops.correction A B F)*(2^d*R.length) + 81*extra A r*d*census 1 1 U)
  grind
end

/-! Robustness of the unrestricted asymptotic price. -/

section
variable {R : List (Box d)} {a p q : Nat}

def alpha (a : Nat) := Kiskadee.direct 531 a
def beta (a : Nat) := Kiskadee.linear 262 438 a
def gamma (a : Nat) := Kiskadee.residual 438 366 a
def penalty (a : Nat) := 81*extra (alpha a) (tune (gamma a))

theorem use_rate (h : Double L) (ha : 1≤a) :
    PanelRate L (alpha a) (beta a) (gamma a) :=
  local_rate Kiskadee.certificate h ha

theorem gamma_pos (a : Nat) : 0<gamma a := Kiskadee.residual_pos (by decide) a _
theorem alpha_pos (a : Nat) : 0<alpha a :=
  Nat.mul_pos (by decide) (show 0<2*a+1 by omega)

/-- No double cover or parity condition is imposed on the retained list. -/
theorem robust (h : Double L) (g : CoversAway L R U) (hd : 4≤d) (ha : 1≤a) :
    12*alpha a*4^d ≤ ((beta a+1)*d+Kiskadee.constant a)*(2^d*R.length) +
      penalty a*d*census 1 1 U :=
  trim h (use_rate h ha) (pays_of_away g) (gamma_pos a) hd

theorem transfer {D H u m : Nat} (hA : 0<A)
    (hr : p*(B+1)<q*(12*A)) (hd : p*D≤d)
    (hs : 12*A*4^d ≤ ((B+1)*d+D)*m+H*d*u) :
    p*4^d ≤ q*d*m+p*H*d*u := by
  have he := Nat.mul_le_mul_right d (show p*(B+1)+1 ≤ q*(12*A) from hr)
  have hm : p*((B+1)*d+D) ≤ q*(12*A)*d := by grind
  have := Nat.mul_le_mul_right m hm
  have := Nat.mul_le_mul_left p hs
  have ha : 0<12*A := Nat.mul_pos (by decide) hA
  have := Nat.le_mul_of_pos_left (p*H*d*u) ha
  apply Nat.le_of_mul_le_mul_left _ ha
  grind

theorem outside (h : Double L) (g : CoversAway L R U)
    (hp : p*131<q*3186) (hd : 4+p*Kiskadee.constant (110*p+1)≤d) :
    p*4^d ≤ q*d*(2^d*R.length) + p*penalty (110*p+1)*d*census 1 1 U :=
  transfer (alpha_pos (110*p+1)) (Kiskadee.tune_for hp) (show p*Kiskadee.constant (110*p+1)≤d by omega)
    (robust h g (by omega) (by omega))

theorem eventual (hp : p*131<q*3186) :
    ∃ D H : Nat, ∀ {n : Nat} {W X : List (Box n)} {u : Weight n},
      D≤n → Double W → CoversAway W X u →
      p*4^n ≤ q*n*(2^n*X.length) + H*n*census 1 1 u := by
  refine ⟨4+p*Kiskadee.constant (110*p+1),p*penalty (110*p+1),?_⟩
  intro n W X u hd hw hx
  exact outside hw hx hp hd
end

/-! Charge the union of the erased rectangles rather than their total mass. -/

section
/-- Count a touched window once, independently of multiplicity. -/
def touch (E : List (Box d)) (v : Window d) := if countAt E v = 0 then 0 else 1

theorem erase (R E : List (Box d)) : CoversAway (R++E) R (touch E) := by
  intro v hv
  have h0 : countAt E v = 0 := by
    unfold touch at hv
    split at hv <;> omega
  have he := List.length_eq_zero_iff.mp h0
  unfold units at *
  rw [List.filter_append,he,List.append_nil]

theorem deletion {p q : Nat} (hp : p*131<q*3186) :
    ∃ D H : Nat, ∀ {n : Nat} {R E : List (Box n)}, D≤n → Double (R++E) →
      p*4^n ≤ q*n*(2^n*R.length) + H*n*census 1 1 (touch E) := by
  obtain ⟨D,H,hh⟩ := eventual hp
  refine ⟨D,H,?_⟩
  intro n R E hd h
  exact hh hd h (erase R E)
end

end Ternary.Loon
