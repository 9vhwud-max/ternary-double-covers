import Ternary.KolkwitziaExponentGain

/-! Apply a binary rule at the target of each simultaneous switch. -/
namespace Ternary.KolkwitziaAmount
open Cycle Lift
set_option maxHeartbeats 19560000
set_option maxRecDepth 19566

open Lower Chart Plover Heron Brant Cormorant Dotterel
open FreesiaPaint FreesiaBinary FreesiaSame FreesiaWitness FreesiaSlice
open KolkwitziaBlend
variable {d n r q F u M H : Nat} {L : List (Box d)}

theorem volume (v : Rule r q F) (L : List (Box d)) (hd : 0<d) :
    d^(2*r) * Brant.tally (fun y => tickets L r y ^ q) ≤
    (d^r)^q*(F * Brant.tally (countCubes L r)) := by
  unfold Brant.tally
  rw [←census_mul,←census_mul,←census_mul]
  apply census_mono
  intro y
  have a := v.2.2 (dirs d) (Ready L y) (colour L y)
    (by rw [dir_size]; exact hd) (coloured L y)
  rw [dir_size] at a
  exact a

end Ternary.KolkwitziaAmount
