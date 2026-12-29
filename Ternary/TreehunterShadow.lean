import Ternary.TreehunterPivot

/-! An adjacent physical chord forces another triangle to stop at the gate. -/
namespace Ternary.Treehunter
open Lower Chart
set_option maxHeartbeats 4050000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Sittella Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
theorem shadow {a b c : Side} {i : Fin 3} (m : mode a b=some i)
    (w : On b c none) (v : ¬ On b c (some i)) (g : Touch a c) :
    ¬ Meet a b c ∧ mode c b≠none ∧ mode c b≠some i := by
  cases a with
  | one j => contradiction
  | omitOne j =>
    cases b with
    | one k => contradiction
    | omitOne k =>
      revert m w v g
      cases c with
      | one t | omitOne t => revert i j k t;decide +kernel

theorem side_test (t : Mark a b x) (v : axis x j=none) :
    On (axis a j) (axis b j) none := by
  have := Fruitdove.marked.mp t j
  rwa [v] at this

theorem common (t : Can a b) (j : Fin d) : Touch (axis a j) (axis b j) :=
  let ⟨_,u⟩ := t
  touch (Fruitdove.marked.mp u j)

theorem Gate.stop (v : Gate L x a b p k) (t : Mark b c x) (l : Can a c)
    (d : c∈L) (e : a≠c) (g : b≠c) (f : p≠c) : Stop a b c k := by
  obtain ⟨i,y,r,s,_,_,z,w⟩ := v
  have u : ¬On (axis b k) (axis c k) (some i) := by
    intro u
    exact f (z.2.2.2.2.2.2.2 c d e g (.inr (w b c t u))).symm
  exact (shadow s (side_test t r) u (common l k)).1

end Ternary.Treehunter
