import Ternary.SeedcrackerDepth

/-! Cuts may switch at any unmarked vertex. -/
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

/-- Crossings of the marked intersection graph, not the physical graph. -/
def cross (P : Box d → Nat) (y : Window d) (b c : Box d) :=
  if P b=P c then 0 else lit y b c

theorem combine (P : Box d → Nat) (x : Window d) (L : List (Box d)) :
    duos L (cross P x)+duos L (CometInd.repair P x)=duos L (lit x) := by
  have a (b c : Box d) : cross P x b c+CometInd.repair P x b c=lit x b c := by
    by_cases z : P b=P c <;> simp [cross,CometInd.repair,z]
  induction L with
  | nil => rfl
  | cons b L ih =>
    have v := congrArg (total L) (funext (a b))
    rw [total_plus] at v
    rw [duos,duos,duos]
    omega

theorem crossing (h : Double L) (P : Box d → Nat) (q : ∀ b, P b≤1)
    (r : charge P L x%2=1) : duos L (cross P x)%2=1 := by
  have := cutParity h P q x
  have := oddGraph h x
  have := combine P x L
  omega

abbrev Switch (d : Nat) := Fin d → Window d → Box d → Prop

/-- A marked vertex must transmit; any other one may relay the signal. -/
noncomputable def gate (G : Switch d) (i : Fin d) (y : Window d) (b : Box d) :=
  if oddHit y b=1 ∨ G i y b then 1 else 0

noncomputable def colour (G : Switch d) (i : Fin d) (y : Window d)
    (v : Fin 3) (b : Box d) :=
  if axis b i=.omitOne v then gate G i y b else 0

theorem binary (G : Switch d) (i : Fin d) (y : Window d) (b : Box d) :
    gate G i y b=0 ∨ gate G i y b=1 := by
  unfold gate;split <;> omega

theorem colour_limit (G : Switch d) (i : Fin d) (y : Window d) (v : Fin 3)
    (b : Box d) : colour G i y v b≤1 := by
  have := binary G i y b
  unfold colour;split <;> omega

theorem signal (G : Switch d) (i : Fin d) (y : Window d) (v : Fin 3)
    (b : Box d) :
    colour G i y v b * oddHit y b=(if axis b i=.omitOne v then oddHit y b else 0) := by
  have t : oddHit y b=0 ∨ oddHit y b=1 := by unfold oddHit;omega
  rcases t with t|t <;> simp [colour,gate,t]

end Ternary.Skatebird
