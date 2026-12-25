import Ternary.MartinAsset

/-! No marked vertex means every edge is even, so its total is even too. -/
namespace Ternary.Martin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis hiding degree
variable {f : Fin d → Fin d}

open Wagtail


open Magpie
theorem no_stamp (H : Hub L s o) (q : sumI (stamp L s)=0) : C L 2%2=0 := by
  have w (i : Fin d) : degree L red i=0 ∧ (i=s → degree L unit s=0) := by
    have t := sumI_ge (stamp L s) i
    rw [q,stamp] at t
    split at t <;> omega
  have z := unit_mass H
  rw [(w s).2 rfl,Nat.mul_zero] at z
  let m : Nat → Nat := fun p => p/2
  have t (i j : Fin d) : Xij L i j=2*m (Xij L i j) := by
    have p := sumI_ge (fun j => red (Xij L i j)) j
    change red (Xij L i j) ≤ degree L red i at p
    rw [(w i).1,red] at p
    have v := half L (w₀:=unit) rfl i
    have u := sumI_ge (fun j => unit (Xij L i j)) j
    change unit (Xij L i j)≤degree L unit i at u
    rw [unit] at u
    unfold m
    split at p <;> split at u <;> omega
  have f := congrArg plane (funext fun i => funext (t i))
  rw [plane_mul] at f
  change plane (Xij L)=2*mass L m at f
  have e : plane (Xij L)=2*C L 2 := sum_Xij L
  have := mass_even L (w₀:=m) rfl
  omega

theorem ternary_sq (k : Nat) : 3^(2*k)%4=1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih]

theorem c_odd (h : Double L) (a : C L 0=0) (b : C L 1=3)
    (ev : d%2=0) : C L 2%2=1 := by
  have u := ternary_sq (d/2)
  rw [show 2*(d/2)=d by omega] at u
  have p := low_residue h
  rw [a,b] at p
  omega

end Ternary.Martin
