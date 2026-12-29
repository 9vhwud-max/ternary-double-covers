import Ternary.CrestedlarkBill

/-! Switch on precisely the vertices with no path to an exit. -/
namespace Ternary.Bronzeeye
open Lower Chart
set_option maxHeartbeats 4200000
set_option maxRecDepth 4206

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

/-- Can the receiver reach a positive-cost split along positive common-side links? -/
inductive Route (L : List (Box d)) (i : Fin d) : Box d → Prop where
  | exit {b c : Box d} : c∈L → splits i b c=1 → 0<slack b c → Route L i b
  | link {b c : Box d} : c∈L → samePair (axis b i) (axis c i)=1 →
      0<passage b c → Route L i c → Route L i b

noncomputable def blocked (L : List (Box d)) : Layout d :=
  fun i b => if Route L i b then false else true

theorem away (L : List (Box d)) (i : Fin d) (b : Box d) :
    blocked L i b=true ↔ ¬ Route L i b := by simp [blocked]

theorem paying (L : List (Box d)) (i : Fin d) (b : Box d) :
    blocked L i b=false ↔ Route L i b := by simp [blocked]

theorem reverse_link (b c : Box d) : passage b c=passage c b := by
  unfold passage ends
  rw [cap b c,reverse_join b c,Nat.add_comm (headcount b c)]

theorem agree (u : b∈L) (v : c∈L) (m : samePair (axis b i) (axis c i)=1)
    (g : 0<passage b c) : blocked L i b=blocked L i c := by
  have a : Route L i b ↔ Route L i c :=
    ⟨fun p => .link u ((same_side _ _).trans m) (by rw [reverse_link];exact g) p,
     fun p => .link v m g p⟩
  simp only [blocked,a]

theorem end_free (i : Fin d) (b : Box d) (v : c∈L) :
    (if blocked L i b then splits i b c*slack b c else 0)=0 := by
  split
  · rename_i t
    by_cases k : splits i b c=0
    · simp [k]
    have f : splits i b c=1 := by
      have g : isPair (axis b i)≤1 := by cases axis b i <;> simp [isPair]
      unfold splits Stoneturner.drop at k ⊢
      omega
    have r : slack b c=0 := Classical.byContradiction fun p =>
      (away _ _ _).mp t (.exit v f (Nat.pos_of_ne_zero p))
    rw [r,Nat.mul_zero]
  rfl

end Ternary.Bronzeeye
