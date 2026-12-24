import Ternary.IbisTransfer

/-! Improved fourth-rank transfer, followed by the exact volume congruence. -/
namespace Ternary.Ibis
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle

variable {d : Nat} {L : List (Box d)} {s i j k : Fin d} {o : Fin d → Z} {f : Fin d → Fin d}

open Hazel

variable {n : Nat} {A : List (Box (n+1))}

theorem star_floor (n : Nat) :
    Floor n 0 3 (2*(n-1)) (5*(n-1)^2+2*(n-1)) :=
  fun _ h a b c => Ibis.paired h a b c

theorem points_floor (n : Nat) : Floor n 6 0 0 (6*(n*(n-1))) := by
  intro B h a b c
  exact Nat.mul_le_mul_left 6 (points_only h a b c).2.2.1

theorem four (hd : 5 ≤ n) (h : Double A)
    (a : C A 0 = 0) (b : C A 1 = 9) (c : C A 2 = 0) (t : C A 3 = n*(n-1)) :
    (3*n+7)*(n*(n-1)) ≤ 16*C A 4 := by
  have p := nine_transfer hd h a b c t (star_floor n) (points_floor n)
  have e (u : Nat) (q : 5 ≤ u) :
      u*(5*(u-1)^2 + 2*(u-1))+6*(u*(u-1)) =
      2*((u-2)*(u*(u-1))) + (3*u+7)*(u*(u-1)) := by
    let y := u-2
    rw [show u=y+2 by unfold y; omega,show y+2-1=y+1 by omega,Nat.add_sub_cancel]
    grind
  rw [e n hd] at p
  omega

theorem eight {B : List (Box 8)} (h : Double B)
    (a : C B 0 = 0) (b : C B 1 = 9) (c : C B 2 = 0) (t : C B 3 = 42) :
    74 ≤ C B 4 := by
  have p := four (n:=7) (by decide) h a b c t
  change 1176 ≤ 16*C B 4 at p; omega

theorem ten {B : List (Box 10)} (h : Double B)
    (a : C B 0 = 0) (b : C B 1 = 9) (c : C B 2 = 0) (t : C B 3 = 72) :
    154 ≤ C B 4 := by
  have p := four (n:=9) (by decide) h a b c t
  change 2448 ≤ 16*C B 4 at p
  have r := mod32 h
  rw [a,b,c,t] at r
  change (594 + 16*C B 4) % 32 = 18 at r
  omega

theorem eleven {B : List (Box 11)} (h : Double B)
    (a : C B 0 = 0) (b : C B 1 = 3) (c : C B 2 = 20) : 88 ≤ C B 3 := by
  have r := Ibis.paired h a b c
  have p := low_residue h
  rw [a,b,c] at p
  change 520 ≤ 6*C B 3 at r
  change (86+8*C B 3) % 16 = 6 at p; omega

end Ternary.Ibis
