import Ternary.BronzeeyeThreshold

/-! A path from the current vertex with every step and exit marked together. -/
namespace Ternary.Reedwarbler
open Lower Chart
set_option maxHeartbeats 4210000
set_option maxRecDepth 4216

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

/-- Every link and the exit must mark the very same window. -/
inductive Open (L : List (Box d)) (i : Fin d) (x : Window d) : Box d → Prop where
  | exit {b c : Box d} : c∈L → oddHit x b=0 → splits i b c=1 →
      visibly i b c x=1 → Open L i x b
  | step {b c : Box d} : c∈L → oddHit x b=0 →
      samePair (axis b i) (axis c i)=1 → lit x b c=1 → Open L i x c → Open L i x b

noncomputable def relay (L : List (Box d)) : Switch d := fun i x b => ¬Open L i x b

def incomingAt (x : Window d) (b c : Box d) :=
  if oddHit x b=0 then endMark x c b else 0

noncomputable def uses (L : List (Box d)) (i : Fin d) (x : Window d) (b c : Box d) :=
  if samePair (axis b i) (axis c i)=1 ∧ Open L i x b then 1 else 0

theorem clear (h : Open L i x b) : oddHit x b=0 := by
  cases h with
  | exit _ z _ _ | step _ z _ _ _ => exact z

theorem state (L : List (Box d)) (i : Fin d) (x : Window d) (b : Box d) :
    gate (relay L) i x b=if Open L i x b then 0 else 1 := by
  by_cases a : Open L i x b
  · simp [gate,relay,a,clear a]
  simp [gate,relay,a]

theorem propagate (u : b∈L) (v : c∈L) (e : samePair (axis b i) (axis c i)=1)
    (m : lit x b c=1) (a : oddHit x b=0) (z : oddHit x c=0) :
    Open L i x b ↔ Open L i x c :=
  ⟨fun p => .step u z ((same_side _ _).trans e) (by rw [litSwap];exact m) p,
   fun p => .step v a e m p⟩

theorem seeing (i : Fin d) (b c : Box d) (x : Window d) :
    visibly i b c x=0 ∨ visibly i b c x=1 := by
  unfold visibly lit
  split <;> omega

end Ternary.Reedwarbler
