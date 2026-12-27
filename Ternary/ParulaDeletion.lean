import Ternary.ParulaPayment

namespace Ternary.Parula
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v c : Window d} {I J : List (Fin d)}
open Plover Loon
open Zosterops (orderRate rankRate fixedRate tune)
variable {U Z : Weight d} {P Q A B F : Nat} {V : Register d}

/-! Convert the shadow price to an estimate for a retained list. -/

section
variable {R : List (Box d)}
theorem tilt_bill (h : Double L) (pr : PanelRate L A B F) (g : Pays L (ledger R) U)
    (s : Shadow U Z)
    (hf : 0<F) (hd : 4≤d) :
    12*A*4^d ≤ ((B+1)*d+Zosterops.correction A B F)*(2^d*R.length) +
      81*priceTag A (tune F)*census 1 1 Z := by
  let r := tune F
  have hr : 0<r := positive hf
  have hd0 : 0<d := by omega
  have hp := paid r h pr g s (P:=d+4) (Q:=d) hd0 (by omega) (by omega) hd0
  have he : (d+4+3*d)^d = 2^d * blockMass d := by
    rw [blockMass,←Nat.mul_pow]
    congr 1; omega
  rw [he,show depth (ledger R)=(fun v => total (units R v) pairs) from rfl,
    show Loon.mass (ledger R)=countAt R from rfl] at hp
  have hm := Nat.mul_le_mul_left
    (2*fixedRate F (d+4)*(r+d) + orderRate A d*r*(2*bulk r+1)) (mass_bound R)
  have hk := Nat.mul_le_mul_left (rankRate B (d+4)*r) (rank_bound R)
  have he' : (d+4)*(r+d) ≤ d*(d+2*r+4) := by
    have := Nat.mul_le_mul_right r hd
    grind
  have ht := Nat.mul_le_mul_right (r*blockMass d*R.length) he'
  have hs : 12*A*d*r*2^d*blockMass d ≤
      d*r*blockMass d*((B+1)*d+Zosterops.correction A B F)*R.length +
      d*r*priceTag A r*census (d+4) d Z := by
    unfold orderRate rankRate fixedRate at *
    unfold priceTag
    unfold Zosterops.correction
    change _ ≤ d*r*blockMass d*((B+1)*d+
      (4*(B+1)+2*r+18*A*(2*bulk r+1)))*R.length + _
    have heq : r=6*F := rfl
    have hi : 12*A*d*r*2^d*blockMass d ≤
        (B*(d+4)*r*d+6*F*(d+4)*(r+d)+18*A*d*r*(2*bulk r+1))*blockMass d*R.length +
        d*r*(12*A*(2*bulk r+1))*census (d+4) d Z := by grind
    rw [←heq] at hi
    grind
  have hw := Nat.mul_le_mul_left (r*priceTag A r) (erase_weight Z hd0)
  have hz := Nat.mul_le_mul_left (2^d) hs
  have hu := Nat.mul_le_mul_left d hw
  apply Nat.le_of_mul_le_mul_left _ (show 0<d*r*blockMass d from
    Nat.mul_pos (Nat.mul_pos hd0 hr) (Nat.pow_pos (by omega)))
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]]
  change _ ≤ d*r*blockMass d *
    (((B+1)*d+Zosterops.correction A B F)*(2^d*R.length) + 81*priceTag A r*census 1 1 Z)
  grind
end

/-! A dimension-independent price per point of the upper shadow. -/

section
variable {R : List (Box d)} {p q : Nat}

/-- No factor d multiplies the size of the shadow. -/
theorem deletion (hp : p*131<q*3186) :
    ∃ D H : Nat, ∀ {n : Nat} {W X : List (Box n)} {u z : Weight n},
      D≤n → Double W → CoversAway W X u → Shadow u z →
      p*4^n ≤ q*n*(2^n*X.length) + H*census 1 1 z := by
  let a := 110*p+1
  let H := 81*priceTag (alpha a) (tune (gamma a))
  refine ⟨4+p*Kiskadee.constant a,p*H,?_⟩
  intro n W X u z hd h g s
  have hs : 12*alpha a*4^n ≤ ((beta a+1)*n+Kiskadee.constant a)*(2^n*X.length) +
      H*census 1 1 z :=
    tilt_bill h (use_rate h (show 1≤a by unfold a; omega)) (pays_of_away g)
      s (gamma_pos a) (by omega)
  have hr : p*(beta a+1)<q*(12*alpha a) := Kiskadee.tune_for hp
  have he := Nat.mul_le_mul_right n (show p*(beta a+1)+1 ≤ q*(12*alpha a) from hr)
  have hm : p*((beta a+1)*n+Kiskadee.constant a) ≤ q*(12*alpha a)*n := by grind
  have := Nat.mul_le_mul_right (2^n*X.length) hm
  have := Nat.mul_le_mul_left p hs
  have ha : 0<12*alpha a := Nat.mul_pos (by decide) (alpha_pos a)
  have := Nat.le_mul_of_pos_left (p*H*census 1 1 z) ha
  apply Nat.le_of_mul_le_mul_left _ ha
  grind
end

end Ternary.Parula
