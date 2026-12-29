import Ternary.SkatebirdAxis

/-! One simultaneous transfer bound for every switching rule. -/
namespace Ternary.Skatebird
open Lower Chart
set_option maxHeartbeats 4170000
set_option maxRecDepth 4176

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {i : Fin d} {v : Fin 3} {u : Cut}

open Chart.Step

theorem collect (h : Double L) (x : Window d) :
    6 ≤ 3*Active.count L x + sumI (fun i => need L i x) := by
  by_cases y : Active.count L x=0
  · obtain ⟨i,p⟩ := (Browncreeper.of_double h).serves _ y
    have := sumI_ge (fun i => need L i x) i
    rw [need,ite_eq_left p] at this
    omega
  have := Quartz.even (Browncreeper.of_double h).balanced x
  omega

theorem axis_pairs (L : List (Box d)) (F : Fin d → Box d → Box d → Nat) :
    sumI (fun i => duos L (F i))=duos L (fun b c => sumI fun i => F i b c) := by
  induction L with
  | nil =>
    simp only [duos]
    exact (by induction d <;> simp_all [sumI])
  | cons b L ih =>
    simp only [duos,sumI_add,sumI_swap,ih]

noncomputable def price (G : Switch d) (b c : Box d) :=
  sumI (fun i => census 1 1 (fun x => toll G i x b c))

theorem routing (h : Double L) (G : Switch d) :
    6*4^d ≤ 3*(2^d*L.length) + duos L (price G) := by
  have a := census_mono 1 1 (collect h)
  rw [census_const,census_add,census_mul,census_count,census_sumI] at a
  rw [show 1+3*1=4 by decide] at a
  have t := sumI_mono (transmit h G)
  simp only [allPairs] at t
  rw [axis_pairs] at t
  unfold price
  omega

end Ternary.Skatebird
