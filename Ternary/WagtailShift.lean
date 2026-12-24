import Ternary.WagtailBound

/-! Retaining the exceptional triple count gives an improved bound under the two-point suspension. -/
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

theorem exceptional (hd : 4 ≤ d) (H : Hub L s o) (F : Routing L s f) :
    12*(d-1)*(2*d+1) + 3*plane (room L s f) ≤
      6*(d+2)*C L 2 + 12*C L 3 + 2*sumT (extra L) := by
  have p := gross H
  have m := measured H
  have q := demand_sum s
  have r := ledger hd H F
  have u : (d+2)*(2*C L 2) = 2*((d+2)*C L 2) := by grind
  have g : 6*(d+2)*C L 2 = 6*((d+2)*C L 2) := Nat.mul_assoc _ _ _
  have v : 12*(d-1)*(2*d+1)+12*d+12 = 3*(8*d*d) := by
    have z : d-1+1 = d := by omega
    grind
  rw [u] at r
  rw [g]
  omega

theorem shifted (hd : 3 ≤ d) (h : Double L) (a : C L 0=2) (b : C L 1=0) :
    10*d*(2*d+3) ≤ (5*d+25)*C L 2 + 12*C L 3 := by
  obtain ⟨x,R,hx,r3,H,z,e,s,p,ranks⟩ := Hazel.suspension h a b
  obtain ⟨j,j0,r⟩ := star H z e
  obtain ⟨o,U⟩ := getHub H z e j0 r
  obtain ⟨f,F⟩ := routing U
  have t := exceptional (by omega) U F
  have u := Hazel.old_cost R hx
  rw [r3] at u
  rw [ranks 2 (by decide),ranks 1 (by decide),b,Nat.add_zero (C L 2)] at t
  have p1 : 12*(d+1-1)*(2*(d+1)+1) = 12*(d*(2*d+3)) := by
    rw [Nat.add_sub_cancel]; grind
  have p2 : 6*(d+1+2)*C L 2 = 6*(d*C L 2)+18*C L 2 := by grind
  have p3 : (5*d+25)*C L 2 = 5*(d*C L 2)+25*C L 2 := by grind
  rw [p1,p2,show (2:Nat)+1=3 by rfl] at t
  rw [Nat.mul_assoc 10,p3]
  omega

theorem forced (hd : 4 ≤ d) (h : Double L) (a : C L 0=0) (b : C L 1=3)
    (e : 10*(d-1)*(2*d+1) = 5*(d+2)*C L 2 + 12*C L 3) :
    5*sumT (extra L) = 6*C L 3 := by
  obtain ⟨s,y,r⟩ := star h a b
  obtain ⟨o,H⟩ := getHub h a b y r
  obtain ⟨f,F⟩ := routing H
  have p := exceptional hd H F
  have t := monoT (F:=fun i j k => 5*extra L i j k) (G:=size3 L) (extra_cost L)
  rw [Myrtle.mulT,size_total] at t
  rw [Nat.mul_assoc 12,Nat.mul_assoc 6] at p
  rw [Nat.mul_assoc 10,Nat.mul_assoc 5] at e; omega

end Ternary.Wagtail
