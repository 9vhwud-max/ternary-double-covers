import Ternary.MagpieVote

/-! The first two units of a unit edge are charged at the centre. -/
namespace Ternary.Magpie
open Lower Chart
set_option maxHeartbeats 930000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis
variable {f : Fin d → Fin d}

open Wagtail

theorem reserve_sum (L : List (Box d)) :
    sumT (reserveAt L)+2*mass L pot = d*mass L pot := by
  have p (i j : Fin d) : sumI (reserveAt L i j)+2*pot (Xij L i j)=d*pot (Xij L i j) := by
    by_cases e : i=j
    · subst i; rw [show reserveAt L j j=(fun _ => 0) by funext k; simp [reserveAt]]
      simp [Xij,pot,rate,sumI_zero]
    have h (k) : reserveAt L i j k =
        if k=i ∨ k=j then 0 else pot (Xij L i j) := by
      unfold reserveAt; grind
    have t := without2 (fun _ => pot (Xij L i j)) e
    rw [funext h]
    rw [p_one] at t
    rw [Nat.mul_comm d]
    omega
  have u := congrArg (fun F => plane F) (funext fun i => funext (p i))
  rw [plane_sum,plane_mul,plane_mul] at u
  exact u

theorem seen_mass (L : List (Box d)) (s : Fin d) :
    plane (seen L s)+4*degree L present s = 8*mass L present := by
  let G (i j : Fin d) := present (Xij L s j)*base s i
  have g (i j : Fin d) : seen L s i j + 2*G i j + 2*G j i=8*present (Xij L i j) := by
    by_cases e : i=j
    · subst j; by_cases a : i=s
      · subst i; simp [seen,Xij,G,present]
      simp [seen,Xij,G,base,a,present]
    by_cases a : i=s
    · subst i; simp [seen,G,base,e,Ne.symm e,present,want] <;> grind
    by_cases b : j=s
    · subst j; rw [seen_rev L s i s,Xij_symm L i s]
      simp [seen,G,base,e,Ne.symm e,present,want] <;> grind
    simp [seen,G,base,e,a,b,present,want] <;> grind
  have t : plane G=degree L present s := by
    simp only [G,plane,sumI_right',sumI_mul,base_sum,Nat.mul_one,degree]
  have w : plane (fun i j => G j i)=plane G := (Sora.transpose G).symm
  have q := congrArg (fun F => plane F) (funext fun i => funext (g i))
  rw [plane_sum,plane_sum,plane_mul,plane_mul,w,t,plane_mul] at q
  change plane (seen L s)+2*degree L present s+2*degree L present s=8*mass L present at q
  omega

theorem value (hd : 6≤d) (p : Nat) :
    8*present p+d*pot p+2*tri p+4*large p+(d-6)*(unit p+two p+tri p)≤d*p+2*pot p+2*unit p := by
  have z : pot p+(unit p+two p+tri p)≤p := by unfold pot rate unit two tri; grind
  have r := Nat.mul_le_mul_left (d-6) z
  rw [Nat.mul_add] at r
  have q : 6*pot p+(d-6)*pot p=d*pot p := by rw [←Nat.add_mul,Nat.add_sub_of_le hd]
  have u : 6*p+(d-6)*p=d*p := by rw [←Nat.add_mul,Nat.add_sub_of_le hd]
  have w : 8*present p+6*pot p+2*tri p+4*large p≤6*p+2*pot p+2*unit p := by
    unfold present pot rate tri unit large; grind
  omega

theorem values (hd : 6≤d) (H : Hub L s o) :
    plane (seen L s) + sumT (reserveAt L)+2*mass L tri+4*mass L large+
    4*(degree L two s+degree L heavy s)+(d-6)*(mass L unit+mass L two+mass L tri) ≤ d*(2*C L 2) := by
  have t := sumI_mono fun i => sumI_mono fun j => value hd (Xij L i j)
  simp only [sumI_add,sumI_mul,sum_Xij] at t
  change 8*mass L present+d*mass L pot+2*mass L tri+4*mass L large+(d-6)*(mass L unit+mass L two+mass L tri)≤
    d*(2*C L 2)+2*mass L pot+2*mass L unit at t
  have := seen_mass L s
  have := reserve_sum L
  have := split_present L s
  have := unit_mass H
  omega

end Ternary.Magpie
