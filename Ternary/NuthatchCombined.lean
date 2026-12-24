import Ternary.NuthatchPrices

/-! Global accounts in the two dimensional ranges, with the premium kept separately. -/
namespace Ternary.Nuthatch
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis
variable {f : Fin d → Fin d}

open Wagtail

theorem edge_price (hd : 8 ≤ d) (H : Hub L s o) (F : Routing L s f) (i j : Fin d) :
    spend L s f i j + Xij L i j + stake L s 1 i j ≤
      d*Xij L i j + 2*votes s f i j + excess L s * stake L s 2 i j := by
  by_cases r : i=j
  · subst j
    have t := normal_price (by omega) H F i i
    simp [Xij] at t
    by_cases h : i=s
    · subst i; simp [stake,mark,Xij,t]
    rw [stake_blank h h,stake_blank h h,t]; simp [Xij]
  by_cases a : i=s
  · subst i; rw [spend_rev,Xij_symm,stake_rev L s 1 s,stake_rev L s 2 s,Wagtail.vote_rev]
    exact outside_price hd H F (Ne.symm r) (Ne.symm r)
  exact outside_price hd H F r a

theorem spend_sum (L : List (Box d)) (s : Fin d) (f : Fin d → Fin d) :
    plane (spend L s f) = plane (seen L s) + sumT (budget L s f) := by
  unfold spend; rw [plane_sum]; rfl

theorem level (hd : 6 ≤ d) (H : Hub L s o) (F : Routing L s f) :
    plane (seen L s) + sumT (budget L s f) ≤ d*(2*C L 2) := by
  have t : plane (spend L s f) ≤ plane (fun i j => d*Xij L i j) :=
    sumI_mono (fun i => sumI_mono (normal_price hd H F i))
  rw [spend_sum,plane_mul,show plane (Xij L) = 2*C L 2 from sum_Xij L] at t
  exact t

theorem steep (hd : 8 ≤ d) (H : Hub L s o) (F : Routing L s f) :
    plane (seen L s) + sumT (budget L s f) + 2*C L 2 ≤ d*(2*C L 2) + 4*(d-1) := by
  have t : plane (fun i j => spend L s f i j + Xij L i j + stake L s 1 i j) ≤
      plane (fun i j => d*Xij L i j + 2*votes s f i j + excess L s * stake L s 2 i j) :=
    sumI_mono (fun i => sumI_mono (edge_price hd H F i))
  rw [plane_sum,plane_sum,plane_sum,plane_sum,plane_mul,plane_mul,plane_mul,spend_sum,
    show plane (Xij L) = 2*C L 2 from sum_Xij L,vote_total] at t
  have := fund hd L s
  omega

theorem normal_tally (hd : 6 ≤ d) (H : Hub L s o) (F : Routing L s f) :
    30*(d-1)*(2*d-1) ≤ 15*d*C L 2 + 30*C L 3 + sumT (premium L s) := by
  have a := net_gross H
  have t := paid H F
  have p := level hd H F
  have q := demand_sum s
  have e : 60*(d-1)*(2*d-1)+15*(12*d) = 15*(8*d*d+4) := by
    have z : d-1+1=d := by omega
    have z' : 2*d-1+1=2*d := by omega
    grind
  rw [Nat.mul_assoc 60] at e
  rw [Nat.mul_assoc 30,Nat.mul_assoc 15]
  rw [Nat.mul_left_comm d] at p
  omega

theorem steep_tally (hd : 8 ≤ d) (H : Hub L s o) (F : Routing L s f) :
    60*(d-1)*(d-1) + 15*C L 2 ≤ 15*d*C L 2 + 30*C L 3 + sumT (premium L s) := by
  have a := net_gross H
  have t := paid H F
  have p := steep hd H F
  have q := demand_sum s
  have e : 120*(d-1)*(d-1)+60*(d-1)+15*(12*d) = 15*(8*d*d+4) := by
    have z : d-1+1=d := by omega
    grind
  rw [Nat.mul_assoc 120] at e
  rw [Nat.mul_assoc 60,Nat.mul_assoc 15]
  rw [Nat.mul_left_comm d] at p
  omega

end Ternary.Nuthatch
