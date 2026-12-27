import Ternary.EuphoniaHeavy

/-! Sum in the distinguished direction before averaging over the transverse pair. -/
namespace Ternary.Euphonia
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Plover Heron Pine Auk Eider Dotterel Flamingo Gallinule
open Blackcap Cassowary Dunnock Skua Hoatzin

variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}
theorem narrow_cost (h : Cell L J v) (hp : halfAt L v=1) (i j : Fin d) :
    2*narrow L v i j*degreeAt L J v ≤
      narrow L v i j*J.length+396626*Xantus.drift L J v := by
  have a := Xantus.light h (by rw [twice h.exactCover,hp])
  have b : 2*degreeAt L J v ≤ J.length+Xantus.drift L J v := by
    unfold Xantus.drift
    omega
  have c := Nat.mul_le_mul_left (narrow L v i j) b
  have f : narrow L v i j≤396626 := slot_limit.1
  have := Nat.mul_le_mul_right (Xantus.drift L J v) f
  grind

theorem broad_cost (h : Cell L J v) (i j : Fin d) :
    broad L v i j*(4*total J (Xantus.balanced L v)+3*degreeAt L J v)≤
      3*broad L v i j*J.length+776820*Xantus.drift L J v := by
  by_cases hp : halfAt L v=2
  · have a := Xantus.reserve h (by rw [twice h.exactCover,hp])
    have t := degree_sum L J v
    have c := Nat.mul_le_mul_left (broad L v i j)
      (show 4*total J (Xantus.balanced L v)+3*degreeAt L J v ≤
        3*J.length+3*Xantus.drift L J v by omega)
    have := Nat.mul_le_mul_right (3*Xantus.drift L J v) (wide_cap L v i j)
    grind
  simp [broad,hp]

def income (L : List (Box d)) (J : List (Fin d)) (v : Window d) (i j : Fin d) :=
  total J (bid L v i j)

theorem low_lane (h : Cell L J v) (hp : halfAt L v=1) (hi : i∈J) (hj : j∈J) :
    income L J v i j+311450*degreeAt L J v+
      (35803*J.length+112732*J.length*(live L v j*live L v i)+
      15240*degreeAt L J v*(live L v j+live L v i)+
      62229*(degreeAt L J v+J.length)*(tri L v j+tri L v i))≤
    J.length*(149496+base)+72454*degreeAt L J v+
      35379*J.length*(live L v j+live L v i)+
      62229*J.length*(tri L v j+tri L v i+
        (tri L v j*live L v i+tri L v i*live L v j))+
      396626*Xantus.drift L J v := by
  have t := equal_on J (fun _ hk => low_refund h hp hi hj hk)
  simp only [total_plus,total_const,total_scale,scale_back] at t
  have a := narrow_cost h hp i j
  have b := shade_used h hi
  have c := shade_used h hj
  have e : (tri L v j+tri L v i)*(live L v j+live L v i)=tri L v j+tri L v i+
      (tri L v j*live L v i+tri L v i*live L v j) := by grind
  rw [←e]
  unfold income degreeAt at *
  grind

theorem high_lane (h : Cell L J v) (hp : 2≤halfAt L v) (hi : i∈J) (hj : j∈J) :
    income L J v i j+311450*degreeAt L J v+
      (17441*degreeAt L J v+121900*degreeAt L J v*(off L v j*off L v i)+
        48958*J.length*(off L v j+off L v i))≤
    J.length*(149496*halfAt L v+base+6470)+91446*J.length*(off L v j*off L v i)+
      82293*degreeAt L J v*(off L v j+off L v i)+776820*Xantus.drift L J v := by
  have t := equal_on J (fun _ hk => high_refund h hp hi hj hk)
  simp only [total_plus,total_const,total_scale,scale_back] at t
  have a := broad_cost h i j
  unfold income degreeAt at *
  grind

end Ternary.Euphonia
