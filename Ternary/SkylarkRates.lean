import Ternary.SkylarkEdges

/-! Counting only unblocked triples in the interior. -/
namespace Ternary.Skylark
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis
variable {f : Fin d → Fin d}
open Wagtail Nuthatch

variable {A B : Fin d → Fin d → Fin d → Nat}

theorem sum_inside (L : List (Box d)) (s : Fin d) (f : Fin d → Fin d) :
    plane (inside L s f) = plane (seen L s) + sumT (trim L s (budget L s f)) := by
  unfold inside; rw [plane_sum]; rfl

theorem bank (H : Hub L s o) (F : Routing L s f) :
    40*(d-1)*(d-2) ≤ 5*plane (inside L s f) + 4*sumT (premium L s) := by
  have a := core_demand (L:=L) (A:=net L s o) s (fun ik u => net_paid H ik u)
  have b := trim_bill (L:=L) (A:=net L s o) (B:=budget L s f) s
    (fun i j k => by
      have q := bill H F i j k
      unfold Bill at q
      have := premium_le L s i j k
      omega)
  rw [sum_inside,Nat.mul_assoc 40]
  rw [Nat.mul_assoc 8] at a
  omega

theorem tables (hd : 6 ≤ d) (H : Hub L s o) (F : Routing L s f)
    (g : ∀ i, Xij L s i=0) :
    20*(d-1)*(d-2) ≤ 5*(d-1)*C L 2+2*sumT (premium L s) ∧
    (8 ≤ d → 10*(d-1)*(2*(d-1)-3) ≤ 5*(d-2)*C L 2+2*sumT (premium L s)) := by
  have t := bank H F
  have x : plane (Xij L) = 2*C L 2 := sum_Xij L
  have b : 40*(d-1)*(d-2)=40*((d-1)*(d-2)) := Nat.mul_assoc ..
  rw [b] at t
  have u : (d-1)*(2*C L 2)=2*((d-1)*C L 2) := Nat.mul_left_comm ..
  constructor
  · have q : plane (inside L s f) ≤ plane (fun i j => (d-1)*Xij L i j) :=
      sumI_mono (fun i => sumI_mono (fun j => (dual hd H F g i j).1))
    rw [plane_mul,x,u] at q
    rw [Nat.mul_assoc 20,Nat.mul_assoc 5]; omega
  intro h
  have q : plane (fun i j => inside L s f i j + Xij L i j) ≤
      plane (fun i j => (d-1)*Xij L i j + 2*votes s f i j) :=
    sumI_mono (fun i => sumI_mono (fun j => (dual hd H F g i j).2 h))
  rw [plane_sum,plane_sum,plane_mul,plane_mul,x,u,vote_total] at q
  have y : (d-2)*C L 2 + C L 2 = (d-1)*C L 2 := by
    rw [← Nat.succ_mul,show (d-2).succ=d-1 by omega]
  have r : (d-1)*(2*(d-1)-3) + (d-1) = 2*((d-1)*(d-2)) := by
    have m : 2*(d-1)-3+1 = 2*(d-2) := by omega
    grind
  rw [Nat.mul_assoc 10,Nat.mul_assoc 5]
  omega

end Ternary.Skylark
