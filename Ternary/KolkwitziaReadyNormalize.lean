import Ternary.KolkwitziaTowerCap

/-! Pass a length bound to the marked mass. -/
namespace Ternary.KolkwitziaReady
open Cycle Lift
set_option maxHeartbeats 19610000
set_option maxRecDepth 19616

open Lower Chart Plover Heron Brant Cormorant Dotterel
open FreesiaPaint FreesiaBinary FreesiaSame FreesiaWitness FreesiaSlice
open KolkwitziaBlend
variable {d n r q F u M H : Nat} {L : List (Box d)}
open KolkwitziaAmount
open KolkwitziaGrowth
open KolkwitziaCube
open KolkwitziaRank
open KolkwitziaTower

def invoice (r q F a : Nat) := (FreesiaIndex.weight r*a)^(r*q)*F

theorem normalize {a : Nat} (length : d*L.length ≤ a*2^d) :
    d*mass L ≤ a*4^d := by
  have e := Nat.mul_le_mul_left (2^d) length
  have h4 : 4^d=2^d*2^d := by rw [←Nat.mul_pow]
  have hm : mass L=2^d*L.length := pure_count L
  rw [hm,h4]
  exact calc
    _ = 2^d*(d*L.length) := by ac_rfl
    _ ≤ _ := e
    _ = _ := by ac_rfl

end Ternary.KolkwitziaReady
