import Ternary.AvocetFace

/-! An exact affine identity on ten ranks at the 503-box face. -/
namespace Ternary.Avocet
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Larch
set_option maxHeartbeats 24000000

variable {L : List (Box 9)}

def bill : Quote 9 :=
  (((Quote.start (b:=270) (fun _ => Linnet.lower8) 38610432000).lift).plus
    (base.scale 59850).lift.lift.lift.lift).charge [0,0,0,0,4788,14383]

def surplus := face 22813623 15295798 9552858 4375206 1072512

theorem verify :
    bill.rhs = 312705406137600 ∧
    ∀ i : Fin 10, bill.fee i.val + 8400*surplus i.val = 617766912000 + 150822000*2^i.val := by
  decide +kernel

theorem upper (h : Double L) (m : L.length ≤ 503) :
    22813623*C L 0 + 15295798*C L 1 + 9552858*C L 2 +
    4375206*C L 3 + 1072512*C L 4 ≤ 472453506 := by
  have y := total_le L (fun x => bill.fee (pairs x) + 8400*surplus (pairs x))
    (fun x => 617766912000 + 150822000*2^pairs x)
    (fun x _ => Nat.le_of_eq (verify.2 ⟨pairs x,Nat.lt_succ_of_le (pairs_le x)⟩))
  unfold surplus at y
  rw [total_plus,total_plus,total_scale,total_scale,face_sum,total_const,Chart.volume h] at y
  have r := bill.valid L h
  rw [verify.1] at r
  omega

end Ternary.Avocet
