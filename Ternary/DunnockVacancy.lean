import Ternary.DunnockDiagonal

/-! An exact square for the common openings of a distinguished empty line. -/
namespace Ternary.Dunnock
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Plover Heron Pine Auk Eider Dotterel Flamingo Gallinule
open Blackcap Cassowary

variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}
/-- A square of a signed difference, represented without casts. -/
def separation (a b : Nat) := (a-b)^2+(b-a)^2

theorem square (a b : Nat) : separation a b+2*a*b=a^2+b^2 := by
  unfold separation
  rcases Nat.le_total a b with h|h
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.add_sub_cancel_left]
    grind
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left,Nat.sub_eq_zero_of_le (by omega)]
  grind

theorem aperture_cap (v u k : Nat) : aperture v u k≤1 :=
  Nat.le_trans (aperture_small ..) (bit_cap ..)

theorem vacancy_ledger (r s t e f g : Nat) (hr : r≤1) (hs : s≤1)
    (ht : t+e≤1) (hf : f≤1) (hg : g≤1) :
    exactVacant r s t e f g+(183750*(t+e)*(r*s)+7500*(r+s)+1242150*(f*g)) =
      base+105000*(r*s)+477750*(f*s+g*r) := by
  have q := Nat.mul_le_mul (Nat.mul_le_mul hr hs) ht
  have z := Nat.mul_le_mul hf hg
  unfold exactVacant
  rw [Nat.mul_assoc 105000,Nat.mul_assoc 1242150,
    Nat.mul_assoc 183750 r s,Nat.mul_assoc 183750 (r*s),Nat.mul_assoc 183750 (t+e),
    Nat.mul_comm (t+e) (r*s)]
  exact Nat.sub_add_cancel (by unfold base; omega)

def stripe (L : List (Box d)) (v : Window d) (i : Fin d) := bit (loadAt L v i) 2
def silentAt (L : List (Box d)) (v : Window d) (k : Fin d) := bit (loadAt L v k) 0
def stripes (L : List (Box d)) (J : List (Fin d)) (v : Window d) := total J (stripe L v)
def countOpen (L : List (Box d)) (J : List (Fin d)) (v : Window d) (k : Fin d) :=
  total J (breach L v k)
def vacancy (L : List (Box d)) (J : List (Fin d)) (v : Window d) (k : Fin d) :=
  total J (fun i => total J (fun j => emptyBid L v i j k))

theorem page_ledger (L : List (Box d)) (J : List (Fin d)) (v : Window d) (k : Fin d) :
    vacancy L J v k+
      (183750*(stripe L v k+silentAt L v k)*stripes L J v^2+
        15000*J.length*stripes L J v+1242150*countOpen L J v k^2)=
    J.length^2*base+105000*stripes L J v^2+955500*countOpen L J v k*stripes L J v := by
  have e (i j : Fin d) :
      emptyBid L v i j k+(183750*(stripe L v k+silentAt L v k)*(stripe L v j*stripe L v i)+
        7500*(stripe L v j+stripe L v i)+1242150*(breach L v k j*breach L v k i))=
      base+105000*(stripe L v j*stripe L v i)+
        477750*(breach L v k j*stripe L v i+breach L v k i*stripe L v j) :=
    vacancy_ledger _ _ _ _ _ _ (bit_cap ..) (bit_cap ..)
      (by unfold bit; repeat' first | split | omega)
      (aperture_cap ..) (aperture_cap ..)
  have u := congrArg (fun f => total J (fun i => total J (f i))) (funext fun i => funext (e i))
  simp only [total_plus,total_scale,scale_back,total_const] at u
  unfold vacancy stripes countOpen
  grind

def tallySquare (L : List (Box d)) (J : List (Fin d)) (v : Window d) (k : Fin d) :=
  separation (13*countOpen L J v k) (5*silentAt L v k*stripes L J v)

theorem silent_key (L : List (Box d)) (J : List (Fin d)) (v : Window d) (k : Fin d) :
    silentAt L v k≤1 ∧
    silentAt L v k*countOpen L J v k=countOpen L J v k := by
  refine ⟨bit_cap ..,?_⟩
  unfold countOpen
  rw [←total_scale]
  apply equal_on
  intro i _
  by_cases e : loadAt L v k=0 <;> simp [silentAt,breach,aperture,bit,e]

theorem tally_balance (L : List (Box d)) (J : List (Fin d)) (v : Window d) (k : Fin d) :
    vacancy L J v k+7350*tallySquare L J v k+183750*stripe L v k*stripes L J v^2+
      15000*J.length*stripes L J v=J.length^2*base+105000*stripes L J v^2 := by
  obtain ⟨u,t⟩ := silent_key L J v k
  have h := page_ledger L J v k
  have hs := square (13*countOpen L J v k) (5*silentAt L v k*stripes L J v)
  have b : silentAt L v k=0 ∨ silentAt L v k=1 := by omega
  unfold tallySquare
  rcases b with e|e
  · rw [e,Nat.zero_mul] at t
    rw [e,←t] at hs h ⊢
    simp only [Nat.zero_mul,Nat.mul_zero,Nat.add_zero] at hs h ⊢
    omega
  rw [e] at hs h ⊢
  have hx := congrArg (fun w => 7350*w) hs
  grind

end Ternary.Dunnock
