import Ternary.SkatebirdTransport

/-! Marked intersections resolved at one coordinate. -/
namespace Ternary.Mangotree
open Lower Chart
set_option maxHeartbeats 4180000
set_option maxRecDepth 4186

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {i : Fin d} {v : Fin 3} {u : Cut}
open Skatebird Forktail Stoneturner Saltator
variable {s t : Side}

def visibly (i : Fin d) (b c : Box d) (x : Window d) :=
  if axis x i=none then 0 else lit x b c

noncomputable def capacity (b c : Box d) := 2^d*adj b c

theorem all_hits (b c : Box d) :
    census 1 1 (fun x => lit x b c) = capacity b c := by
  have := liveCount [b,c]
  simpa [capacity,CometInd.edges,duos,total] using this

theorem selected (j : Fin (d+1)) (x : Window d) (u : Cut) (b c : Box (d+1)) :
    Mark b c (extendAt x j u) ↔ On (axis b j) (axis c j) u ∧
      Mark (shrink b j) (shrink c j) x := by
  induction d with
  | zero =>
    rw [show j=0 by omega]
    exact mark b.1 c.1 b.2 c.2 u x
  | succ d ih =>
    cases j using Fin.cases with
    | zero => exact mark b.1 c.1 b.2 c.2 u x
    | succ j =>
      change Mark (d:=d+2) (b.1,b.2) (c.1,c.2) (x.1,extendAt x.2 j u) ↔
        On (axis b.2 j) (axis c.2 j) u ∧
          Mark (d:=d+1) (b.1,shrink b.2 j) (c.1,shrink c.2 j) (x.1,x.2)
      rw [Forktail.mark,Forktail.mark,ih]
      exact and_left_comm

theorem selected_eq (j : Fin (d+1)) (x : Window d) (u : Cut) (b c : Box (d+1)) :
    lit (extendAt x j u) b c =
      weight (axis b j) (axis c j) u%2 * lit x (shrink b j) (shrink c j) := by
  have e := selected j x u b c
  unfold Mark On at e
  have p : weight (axis b j) (axis c j) u%2=0 ∨ weight (axis b j) (axis c j) u%2=1 := by omega
  have w : lit (extendAt x j u) b c≤1 := by unfold lit;omega
  have v : lit x (shrink b j) (shrink c j)≤1 := by unfold lit;omega
  rcases p with p|p <;> rw [p] <;> simp only [Nat.zero_mul,Nat.one_mul] <;> omega

theorem letter_count (s t : Side) :
    2*(weight s t (some 0)%2 + weight s t (some 1)%2 + weight s t (some 2)%2) =
    (1+samePair s t)*Greylag.four (fun u => weight s t u%2) := by
  cases s with
  | one i | omitOne i =>
    cases t with
    | one j | omitOne j => revert i j;decide +kernel

end Ternary.Mangotree
