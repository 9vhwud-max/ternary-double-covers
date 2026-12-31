import Ternary.GoldbirdTight

/-! The canonical frequencies are bounded affine functions. -/
namespace Ternary.Goldbird
open Cycle Lift
set_option maxHeartbeats 6780000
set_option maxRecDepth 6786

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail Sandwing Windhover Dryad Cloudwing Blossomwing Dodo
open Stonebird Goldwing Waterdove Chinwing Plumelet Skyrunner Antwing Pipette
variable {d : Nat} {L : List Tile} {b : Tile} {x y : Pt}



theorem affine_constant {D : Nat} (t : 3≤D) (F : Nat → Nat) (p q : Nat)
    (l : F 0 ≤ 2) (r : F D ≤ 2)
    (u : ∀ i, i<D → F (i+1)+p = F i+q) :
    ∀ i, i≤D → F i = F 0 := by
  have formula (i : Nat) (k : i≤D) : F i+i*p = F 0+i*q := by
    induction i with
    | zero => simp
    | succ i ih =>
      have v := u i (by omega)
      have w := ih (by omega)
      rw [Nat.succ_mul,Nat.succ_mul]
      omega
  have g := formula D (by omega)
  have eq : p=q := by
    by_cases h : p<q
    · have z := Nat.mul_le_mul_left D (show p+1≤q by omega)
      rw [Nat.mul_add,Nat.mul_one] at z
      omega
    by_cases h' : q<p
    · have z := Nat.mul_le_mul_left D (show q+1≤p by omega)
      rw [Nat.mul_add,Nat.mul_one] at z
      omega
    omega
  subst p
  intro i k
  have z := formula i k
  omega

theorem uniform_freq (v : Close d L) (a : Hue) (i : Nat) (m : i≤d) :
    freq d L a i = freq d L a 0 := by
  have t := v.dim
  obtain ⟨p,q,r⟩ := ends v
  unfold value at p q r
  rcases hues a with rfl|rfl|rfl
  · refine affine_constant (D:=d) (by omega) (freq d L 0)
      (freq d L 1 0) (freq d L 1 1) (by omega) (by omega) ?_ i m
    intro j k
    have a := every v (i:=j+1) (j:=0) (k:=d-1-j) (by omega)
    have b := every v (i:=j) (j:=1) (k:=d-1-j) (by omega)
    unfold value at a b
    omega
  · refine affine_constant (D:=d) (by omega) (freq d L 1)
      (freq d L 0 0) (freq d L 0 1) (by omega) (by omega) ?_ i m
    intro j k
    have a := every v (i:=0) (j:=j+1) (k:=d-1-j) (by omega)
    have b := every v (i:=1) (j:=j) (k:=d-1-j) (by omega)
    unfold value at a b
    omega
  · refine affine_constant (D:=d) (by omega) (freq d L 2)
      (freq d L 0 0) (freq d L 0 1) (by omega) (by omega) ?_ i m
    intro j k
    have a := every v (i:=0) (j:=d-1-j) (k:=j+1) (by omega)
    have b := every v (i:=1) (j:=d-1-j) (k:=j) (by omega)
    unfold value at a b
    omega

end Ternary.Goldbird
