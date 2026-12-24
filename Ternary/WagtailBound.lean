import Ternary.WagtailOdd

/-! A rank-three bound with arbitrary pair-support graph, and the first odd-order excess. -/
namespace Ternary.Wagtail
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis
variable {f : Fin d → Fin d}

theorem transfer (hd : 4 ≤ d) (H : Hub L s o) (F : Routing L s f) :
    20*(d-1)*(2*d+1) + 5*plane (room L s f) ≤ 10*(d+2)*C L 2 + 24*C L 3 := by
  have p := bill_plane H
  have q := demand_sum s
  have r := ledger hd H F
  have u : (d+2)*(2*C L 2) = 2*((d+2)*C L 2) := by grind
  have g : 10*(d+2)*C L 2 = 10*((d+2)*C L 2) := Nat.mul_assoc _ _ _
  have v : 20*(d-1)*(2*d+1)+20*d+20 = 5*(8*d*d) := by
    have z : d-1+1 = d := by omega
    grind
  rw [u] at r
  rw [g]
  omega

theorem arbitrary (hd : 4 ≤ d) (h : Double L) (a : C L 0=0) (b : C L 1=3) :
    10*(d-1)*(2*d+1) ≤ 5*(d+2)*C L 2 + 12*C L 3 := by
  obtain ⟨s,y,r⟩ := star h a b
  obtain ⟨o,H⟩ := getHub h a b y r
  obtain ⟨f,F⟩ := routing H
  have q := transfer hd H F
  rw [Nat.mul_assoc 20,Nat.mul_assoc 10] at q
  rw [Nat.mul_assoc 10,Nat.mul_assoc 5]
  omega

theorem one_extra (hd : 4 ≤ d) (ev : d%2=0) (h : Double L)
    (a : C L 0=0) (b : C L 1=3) (c : C L 2+1=2*d) :
    5*d*(d-2) ≤ 6*C L 3 := by
  obtain ⟨s,y,r⟩ := star h a b
  obtain ⟨o,H⟩ := getHub h a b y r
  obtain ⟨f,F⟩ := routing H
  have q := transfer hd H F
  have t := odd_room H F (by omega) (by omega)
  have e : 20*(d-1)*(2*d+1) + 10*d = 10*(d+2)*C L 2 + 4*(5*d*(d-2)) := by
    have z : d-1+1 = d := by omega
    have w : d-2+2 = d := by omega
    grind
  omega

theorem six {L : List (Box 6)} (h : Double L)
    (a : C L 0=0) (b : C L 1=3) (c : C L 2=11) : 20 ≤ C L 3 := by
  have := one_extra (by decide) (by decide) h a b (by omega)
  omega

theorem eight {L : List (Box 8)} (h : Double L)
    (a : C L 0=0) (b : C L 1=3) (c : C L 2=15) : 40 ≤ C L 3 := by
  have := one_extra (by decide) (by decide) h a b (by omega)
  omega

end Ternary.Wagtail
