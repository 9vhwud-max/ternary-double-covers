import Ternary.SilverbillBundle

/-! Two vertex parity bits on every child of a pressured hole. -/
namespace Ternary.Silverbill
open Lower Chart
set_option maxHeartbeats 4270000
set_option maxRecDepth 4276

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {i : Fin d} {v : Fin 3} {u : Cut}
open Skatebird Forktail Stoneturner Saltator
variable {s t : Side}
open Mangotree Turnstone Chart.Step
variable {r : Layout d}
open Crestedlark
variable {k : Nat}
variable {p q : Nat}
open Coppersmith Duskywing
variable {A B : List (Box d)}
def chargeAt (L : List (Box d)) (i : Fin d) (x : Window d) :=
  if Active.count L x=0 then 0 else total L fun b => localBit L b x i

variable {U : List (Box (d+1))} {j : Fin (d+1)}

theorem positive (h : Double U) (m : Pressure U j (extendAt x j none)) (l : Fin 3) :
    0<Active.count U (extendAt x j (some l)) := by
  obtain ⟨v,z⟩ : ∃ v : Fin 3, v≠l := by
    by_cases w : l=0
    · exact ⟨1,by omega⟩
    exact ⟨0,Ne.symm w⟩
  let y := extendAt x j (some l)
  have f : CometInd.charge (colour alwaysOn j y v) U y%2=1 := by
    have a := (Browncreeper.of_double h).balanced
    have t := (Weka.exact_test a x j).mp m
    rw [marked_sum alwaysOn U j x z,Fernbird.common a t.1 v]
    exact t.2
  have t : CometInd.charge (colour alwaysOn j y v) U y≤Active.count U y := by
    apply total_le
    intro b _
    rw [Skatebird.signal]
    split <;> omega
  change 0<Active.count U y
  omega

theorem two (h : Double U) (m : Pressure U j (extendAt x j none)) (l : Fin 3) :
    2≤chargeAt U j (extendAt x j (some l)) := by
  have n := positive h m l
  let y := extendAt x j (some l)
  rw [chargeAt,ite_eq_right (Nat.ne_of_gt n)]
  apply Nat.le_trans _ (counted U j y)
  have t (v : Fin 3) (z : v≠l) : bundle U j y v%2=1 := by
    rw [bundle_odd]
    exact pass h alwaysOn m z
  have := t 0
  have := t 1
  have := t 2
  unfold sum3
  omega

theorem send (h : Double U) (j : Fin (d+1)) (x : Window d) :
    Greylag.four (fun u => need U j (extendAt x j u)) ≤
      Greylag.four (fun u => chargeAt U j (extendAt x j u)) := by
  have e (k : Fin 3) : need U j (extendAt x j (some k))=0 := by
    have n : ¬Pressure U j (extendAt x j (some k)) := fun p => by
      have := p.1
      rw [at_new] at this
      contradiction
    simp [need,n]
  simp only [Greylag.four,e]
  by_cases m : Pressure U j (extendAt x j none)
  · have := Silverbill.two h m 0
    have := Silverbill.two h m 1
    have := Silverbill.two h m 2
    rw [need,ite_eq_left m]
    omega
  rw [need,ite_eq_right m]
  omega

end Ternary.Silverbill
