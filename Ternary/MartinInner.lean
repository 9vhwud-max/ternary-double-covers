import Ternary.MartinTrim

/-! Removing a central third direction lowers the slope by one. -/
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
open Skylark

theorem inner_sum (g : ∀ i, Xij L s i=0) (hd : 3≤d) :
    sumT (trim L s (reserveAt L)) ≤ (d-3)*mass L pot := by
  have q (i j : Fin d) :
      sumI (trim L s (reserveAt L) i j)+pot (Xij L i j) ≤ sumI (reserveAt L i j) := by
    have e (x : Xij L i j=0) : reserveAt L i j s=0 := by simp [reserveAt,x,pot,rate]
    have t := remove_pivot (A:=reserveAt L) e
    have r : reserveAt L i j s=pot (Xij L i j) := by
      by_cases u : Xij L i j = 0
      · rw [e u,u]; rfl
      have a : i≠j := by intro f; subst i; simp [Xij] at u
      have b : i≠s := by intro f; subst i; exact u (g j)
      have c : j≠s := by intro f; subst j; exact u ((Xij_symm _ _ _).trans (g i))
      simp [reserveAt,a,b,c]
    rwa [r] at t
  have x := sumI_mono (fun i => sumI_mono (q i))
  simp only [sumI_add] at x
  change sumT (trim L s (reserveAt L))+mass L pot≤sumT (reserveAt L) at x
  have := reserve_sum L
  have y : (d-3)*mass L pot+3*mass L pot=d*mass L pot := by
    rw [←Nat.add_mul,Nat.sub_add_cancel hd]
  omega

theorem coin (hd : 10≤d) {p : Nat} (f : p≠1) :
    8*present p+(d-3)*pot p+(d-3)*red p ≤ (d-3)*p+8*heavy p+two p := by
  by_cases u : p=2
  · subst p
    rw [show present 2=1 by decide,show pot 2=1 by decide,show red 2=0 by decide,
      show heavy 2=0 by decide,show two 2=1 by decide]
    omega
  have x : pot p+red p≤p := by unfold pot rate red; grind
  have t := Nat.mul_le_mul_left (d-3) x
  rw [Nat.mul_add] at t
  have e : present p=heavy p := by unfold present heavy; grind
  omega

theorem inner_assets (hd : 10≤d) (H : Hub L s o) (g : ∀ i, Xij L s i=0) :
    plane (seen L s)+sumT (trim L s (reserveAt L))+(d-3)*mass L red ≤
      2*((d-3)*C L 2)+8*mass L heavy+mass L two := by
  have h := sumI_mono fun i => sumI_mono fun j => coin hd (no_unit H g i j)
  simp only [sumI_add,sumI_mul,sum_Xij] at h
  change 8*mass L present+(d-3)*mass L pot+(d-3)*mass L red ≤
    (d-3)*(2*C L 2)+8*mass L heavy+mass L two at h
  rw [Nat.mul_left_comm (d-3) 2] at h
  have := seen_mass L s
  have := inner_sum g (by omega)
  omega

end Ternary.Martin
