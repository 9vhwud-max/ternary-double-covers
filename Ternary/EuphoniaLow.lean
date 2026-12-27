import Ternary.DunnockStrict

/-! Remove shifts from the light-cell price. -/
namespace Ternary.Euphonia
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Plover Heron Pine Auk Eider Dotterel Flamingo Gallinule
open Blackcap Cassowary Dunnock Skua Hoatzin

variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}
/-- The subtractions in the positive prices do not truncate.
Keep all mixed terms on their original side of the ledger. -/
theorem light_full (w a aa d h : Nat) (hw : w≤396626)
    (ha : a≤2) (hd : d≤2) (ht : aa≤1) (hh : h≤1) :
    w+35803+112732*aa+15240*h*a+62229*d*(h+1)+311450*h≤base := by
  have q := Nat.mul_le_mul (Nat.mul_le_mul_left 15240 hh) ha
  have r := Nat.mul_le_mul (Nat.mul_le_mul_left 62229 hd) (Nat.add_le_add_right hh 1)
  unfold base; omega

theorem heavy_full (w b bb h : Nat) (hw : w≤258940)
    (hb : b≤2) (ht : bb≤1) (hh : h≤1) :
    17441*h+121900*h*bb+48958*b+3*w+311450*h≤base := by
  have q := Nat.mul_le_mul (Nat.mul_le_mul_left 121900 hh) ht
  unfold base; omega

theorem refund (p v a b : Nat) (h : a+b≤base) :
    149496*p+(base+v-a)-b+b+a=149496*p+base+v := by omega

def tri (L : List (Box d)) (v : Window d) (i : Fin d) := bit (loadAt L v i) 3
def narrow (L : List (Box d)) (v : Window d) (i j : Fin d) :=
  thin (Dunnock.mass L v i j) (loadAt L v j) (loadAt L v i)
def broad (L : List (Box d)) (v : Window d) (i j : Fin d) :=
  if halfAt L v=2 then thick (Dunnock.mass L v i j) (loadAt L v j) (loadAt L v i) else 0

theorem shade_used (h : Cell L J v) (hi : i∈J) :
    tri L v i*live L v i=tri L v i := by
  rw [h.parity hi]
  unfold tri bit
  split
  · rename_i e; rw [e]
  simp

theorem low_refund (h : Cell L J v) (hp : halfAt L v=1) (hi : i∈J) (hj : j∈J) (hk : k∈J) :
    bid L v i j k+311450*live L v k+
      (narrow L v i j+35803+112732*(live L v j*live L v i)+
        15240*live L v k*(live L v j+live L v i)+
        62229*(tri L v j+tri L v i)*(live L v k+1))=
    149496+base+((2*narrow L v i j+72454)*live L v k+
      35379*(live L v j+live L v i)+62229*(tri L v j+tri L v i)*(live L v j+live L v i)) := by
  have hu := light_full (narrow L v i j) (live L v j+live L v i)
    (live L v j*live L v i) (tri L v j+tri L v i) (live L v k)
    slot_limit.1 (Nat.add_le_add (live_bit ..) (live_bit ..))
    (Nat.add_le_add (bit_cap ..) (bit_cap ..))
    (Nat.mul_le_mul (live_bit ..) (live_bit ..)) (live_bit ..)
  have t := refund 1 ((2*narrow L v i j+72454)*live L v k+
    35379*(live L v j+live L v i)+62229*(tri L v j+tri L v i)*(live L v j+live L v i)) _ _ hu
  rw [h.parity hi,h.parity hj,h.parity hk] at t ⊢
  unfold narrow tri at t
  simp only [bid,Blackcap.fee,positiveFee,hp,show (1:Nat)≠0 by decide,
    ite_true,ite_false,lightFee,narrow,tri]
  omega

end Ternary.Euphonia
