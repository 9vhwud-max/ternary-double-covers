import Ternary.WhipbirdExamples

/-! Resolve each crossing into an oriented split at the end of one colour. -/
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
/-- Count a split only if it occurs an odd number of times at the same end. -/
def sideSum (A : List (Box d)) (b : Box d) (x : Window d) (i : Fin d) :=
  total A fun c => splits i b c*lit x b c

def localBit (A : List (Box d)) (b : Box d) (x : Window d) (i : Fin d) :=
  sideSum A b x i%2

def polarity (A : List (Box d)) (b : Box d) (x : Window d) :=
  sumI fun i => localBit A b x i

def byColour (i : Fin d) (v : Fin 3) (x : Window d) (b c : Box d) :=
  if axis b i=.omitOne v then splits i b c*lit x b c else 0

def alwaysOn : Switch d := fun _ _ _ => True

theorem flag (i : Fin d) (v : Fin 3) (x : Window d) (b : Box d) :
    colour alwaysOn i x v b=(if axis b i=.omitOne v then 1 else 0) := by
  simp [colour,gate,alwaysOn]

theorem split_at (i : Fin d) (v : Fin 3) (x : Window d) (b c : Box d) :
    byColour i v x b c =
      (if axis b i=.omitOne v ∧ axis c i≠.omitOne v then lit x b c else 0) := by
  by_cases a : axis b i=.omitOne v
  · by_cases s : axis c i=.omitOne v
    · simp [byColour,splits,Stoneturner.drop,samePair,a,s]
    simp [byColour,splits,Stoneturner.drop,samePair,isPair,a,s,Ne.symm s]
  simp [byColour,a]

theorem compare (i : Fin d) (v : Fin 3) (x : Window d) (b c : Box d) :
    byColour i v x b c + byColour i v x c b =
      Skatebird.cross (colour alwaysOn i x v) x b c := by
  rw [split_at,split_at,litSwap x c b,Skatebird.cross,flag,flag]
  by_cases u : axis b i=.omitOne v <;> by_cases w : axis c i=.omitOne v <;> simp [u,w]

end Ternary.Silverbill
