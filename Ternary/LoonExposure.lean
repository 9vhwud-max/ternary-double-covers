import Ternary.LoonSampling

namespace Ternary.Loon
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v c : Window d} {I : List (Fin d)}
open Plover Pine
open Zosterops (orderRate rankRate fixedRate tune)
variable {U : Weight d} {P Q A B F : Nat}

/-! A flat price for arbitrary erasures and its change under a small tilt. -/

section
variable {V : Register d}

/-- The exceptional price has no dependence on the number of marks
at a discarded position. -/
def extra (A r : Nat) := 12*A*(2*bulk r+1+2*expansion r)
def flat (A r : Nat) := r+6*A*(2*bulk r+1)

theorem extra_bill {r : Nat} (hr : 0<r) (hd : 0<d) :
    12*A*(r*(2*bulk r+1)+(r+d)*expansion r) ≤ r*extra A r*d := by
  have er : r≤r*d := Nat.le_mul_of_pos_right _ hd
  have ed : d≤r*d := Nat.le_mul_of_pos_left _ hr
  have := Nat.mul_le_mul_right (12*A*(2*bulk r+1)) er
  have := Nat.mul_le_mul_right (12*A*expansion r) (show r+d≤2*(r*d) by omega)
  unfold extra
  grind

theorem positive (hf : 0<F) : 0<tune F := Nat.mul_pos (by decide) hf

theorem unweighted (h : Double L) (pr : PanelRate L A B F) (g : Pays L V U)
    (hf : 0<F) (hd : 0<d) :
    12*A*4^d ≤ 2*B*census 1 1 (depth V) +
      (d+flat A (tune F))*census 1 1 (mass V) +
        extra A (tune F)*d*census 1 1 U := by
  have hp := paid (tune F) h pr g (P:=1) (Q:=1) (by decide) (by decide) (by decide) hd
  have hu := Nat.mul_le_mul_right (census 1 1 U) (extra_bill (A:=A) (positive hf) hd)
  have hm := Nat.mul_le_mul_right ((tune F+d)*census 1 1 (mass V))
    (show 2*F≤tune F by unfold tune; omega)
  apply Nat.le_of_mul_le_mul_left _ (positive hf)
  unfold orderRate rankRate fixedRate at hp
  rw [show 1+3*1=4 by decide] at hp
  unfold flat
  grind

theorem compare_counts (U : Weight d) (P Q : Nat) (hq : Q≤P) :
    census P Q U ≤ P^d*census 1 1 U := by
  induction d with
  | zero => simp [census]
  | succ n ih =>
    have hs := ih (fun v => U (none,v))
    have h0 := ih (fun v => U (some 0,v))
    have h1 := ih (fun v => U (some 1,v))
    have h2 := ih (fun v => U (some 2,v))
    have hx := Nat.mul_le_mul_right
      (census P Q (fun v => U (some 0,v)) + census P Q (fun v => U (some 1,v)) +
        census P Q (fun v => U (some 2,v))) hq
    have := Nat.mul_le_mul_left P hs
    have := Nat.mul_le_mul_left P h0
    have := Nat.mul_le_mul_left P h1
    have := Nat.mul_le_mul_left P h2
    simp only [census,census_add,census_mul,Nat.pow_succ]
    grind

theorem erase_weight (U : Weight d) (hd : 0<d) :
    2^d*census (d+4) d U ≤ 81*blockMass d*census 1 1 U := by
  have he := Nat.mul_le_mul_left (2^d) (compare_counts U (d+4) d (by omega))
  have hi : (d+4)^d ≤ 81*(d+1)^d := by
    have ht : (d+4)^d ≤ (d+2*2)^d := Nat.pow_le_pow_left (by omega) _
    apply Nat.le_trans ht
    have hm := Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left (show d≤d+1 by omega) d)
    exact Nat.le_trans (inflate_steps d 2 d hd (Nat.le_refl _)) hm
  have := Nat.mul_le_mul_right (2^d*census 1 1 U) hi
  rw [blockMass,Nat.mul_pow]
  grind
end

end Ternary.Loon
