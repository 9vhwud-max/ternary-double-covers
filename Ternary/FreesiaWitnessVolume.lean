import Ternary.FreesiaWitnessForce

/-! Count aligned arrays at the targets of switches. -/
namespace Ternary.FreesiaWitness
open Cycle Lift
set_option maxHeartbeats 17370000
set_option maxRecDepth 17376

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPaint FreesiaRecord FreesiaRank FreesiaCube
variable {L : List (Box d)} {c : Window d} {A : List (List (Fin d))}
open FreesiaBinary
open FreesiaSame
open FreesiaChoose
open FreesiaPaid
noncomputable def countCubes (L : List (Box d)) (r : Nat) (c : Window d) :=
  cubes (dirs d) r (Ready L c) (colour L c)

theorem mass_grid (L : List (Box d)) (r : Nat) (hd : 0<d) :
    d^(2*r) * Brant.tally (fun v => tickets L r v ^ rank r 2) ≤
    (d^r)^(rank r 2)*(FreesiaRank.factor r 2 * Brant.tally (countCubes L r)) := by
  unfold Brant.tally
  rw [←census_mul,←census_mul,←census_mul]
  apply census_mono
  intro v
  have a := supersaturate (dirs d) (Ready L v) (colour L v) palette r
    (by rw [dir_size]; exact hd) (coloured L v)
  rw [dir_size] at a
  exact a

end Ternary.FreesiaWitness
