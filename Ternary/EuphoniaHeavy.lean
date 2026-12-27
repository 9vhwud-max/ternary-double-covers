import Ternary.EuphoniaLow

/-! Expanded cost at arbitrary high multiplicity. -/
namespace Ternary.Euphonia
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Plover Heron Pine Auk Eider Dotterel Flamingo Gallinule
open Blackcap Cassowary Dunnock Skua Hoatzin

variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}
theorem off_eq (h : Cell L J v) (hi : i∈J) (hj : j∈J) :
    2-(loadAt L v j%2+loadAt L v i%2)=off L v j+off L v i := by
  unfold off; rw [h.parity hi,h.parity hj]; omega

theorem off_small (L : List (Box d)) (v : Window d) (i : Fin d) : off L v i≤1 :=
  Nat.sub_le _ _

theorem wide_cap (L : List (Box d)) (v : Window d) (i j : Fin d) :
    broad L v i j≤258940 := by
  unfold broad; split
  · exact slot_limit.2
  decide

theorem high_refund (h : Cell L J v) (hp : 2≤halfAt L v) (hi : i∈J) (hj : j∈J) (hk : k∈J) :
    bid L v i j k+311450*live L v k+
      (17441*live L v k+121900*live L v k*(off L v j*off L v i)+
        48958*(off L v j+off L v i)+3*broad L v i j)=
    149496*halfAt L v+base+(6470+91446*(off L v j*off L v i)+
      82293*live L v k*(off L v j+off L v i)+
      broad L v i j*(4*Xantus.balanced L v k+3*live L v k)) := by
  have hu := heavy_full (broad L v i j) (off L v j+off L v i)
    (off L v j*off L v i) (live L v k) (wide_cap ..)
    (Nat.add_le_add (off_small ..) (off_small ..)) (Nat.mul_le_mul (off_small ..) (off_small ..))
    (live_bit ..)
  have t := refund (halfAt L v) (6470+91446*(off L v j*off L v i)+
      82293*live L v k*(off L v j+off L v i)+
      broad L v i j*(4*Xantus.balanced L v k+3*live L v k)) _ _ hu
  have he : (1-loadAt L v j%2)*(1-loadAt L v i%2)=off L v j*off L v i := by
    rw [off,off,h.parity hi,h.parity hj]
  rw [h.parity hk] at t ⊢
  unfold broad at t
  simp only [bid,Blackcap.fee,positiveFee,show halfAt L v≠0 by omega,
    show halfAt L v≠1 by omega,ite_false,heavyFee,broad,he,off_eq h hi hj]
  omega

end Ternary.Euphonia
