import Ternary.SkuaPool

/-! Sending the new price back to assigned parents. -/
namespace Ternary.Skua
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine

def orderRate (a Q : Nat) := 6*demand a*Q
def rankRate (a P : Nat) := unitPrice a*P
def fixedRate (a P : Nat) := toll a*P

theorem joint_block (h : Double L) (P : Nat) {Q : Nat} (hq : 0<Q)
    {a : Nat} (ha : 1≤a) (hi : I.Nodup) :
    orderRate a Q * census P Q (orders L I) ≤
      rankRate a P * census P Q (priceAt L I) +
        fixedRate a P * census P Q (countAt L) +
        orderRate a Q * census P Q (fails L I) := by
  have := Nat.mul_le_mul_left (demand a) (invoice h P Q I)
  have := Nat.mul_le_mul_left P (combined P hq h ha hi)
  unfold orderRate rankRate fixedRate
  grind

end Ternary.Skua
