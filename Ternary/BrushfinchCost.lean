import Ternary.BrushfinchSlot

/-! Coordinate changes preserve the count used for descent in the singleton sides. -/
namespace Ternary.Brushfinch
open Lower Chart
set_option maxHeartbeats 4920000
set_option maxRecDepth 4926

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}
open Gouldian Active
open Parrotfinch
open Jackalhawk
open Crestedhawk
open Yellowcrown
variable {i : Fin (d+1)} {l m n r : Box (d+1)}

open Tuftbill
variable {w : Side} {f : Box d}
open Leaflove
open Halfcollar
open Rivertern
open Blackbun
open Yellowfront
open Oriolefinch
open Woodshrike
variable {j o : Fin 3} {N : List (Box d)}
open Malimbe
variable {D : Nat} {F : Box d → Box D}

/-- Number of singleton sides, with occurrence multiplicity. -/
def thin : {d : Nat} → Box d → Nat
  | 0, _ => 0
  | _+1, (s,a) => val s none+thin a

theorem thin_head (l : Box (d+1)) : thin l=val l.1 none+thin l.2 := rfl

theorem remove_slot (l : Box (d+1)) (i : Fin (d+1)) :
    thin l=val (axis l i) none+thin (shrink l i) := by
  induction d with
  | zero =>
    rw [show i=0 by omega]
    rfl
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change val l.1 none+thin l.2=val (axis l.2 j) none+(val l.1 none+thin (shrink l.2 j))
      rw [ih,Nat.add_left_comm]

theorem cost_raise (G : List (Box (d+1))) (i : Fin (d+1)) :
    total (G.map (raiseAt i)) thin=total G thin := by
  induction G with
  | nil => rfl
  | cons b G ih =>
    rw [List.map_cons,total_cons,ih,total_cons]
    exact congrArg (· + total G thin) (remove_slot b i).symm

theorem find_slot (h : ¬Elm.Pure G) : ∃ i, 0<orders (G.map (raiseAt i)) none := by
  apply Classical.byContradiction
  intro t
  apply h
  intro b m
  apply Roughleg.from_pairs
  intro i
  have k : raiseAt i b∈G.map (raiseAt i) := List.mem_map.mpr ⟨b,m,rfl⟩
  by_cases u : port (axis b i) none=true
  · exact False.elim (t ⟨i,reaches _ k u⟩)
  cases f : axis b i with
  | one v => rw [f] at u;exact False.elim (u rfl)
  | omitOne v => rfl

end Ternary.Brushfinch
