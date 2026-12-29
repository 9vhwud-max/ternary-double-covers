import Ternary.TreehunterShadow

/-! Two neighbouring repairs cannot use the same star in a long path. -/
namespace Ternary.Chukar
open Lower Chart
set_option maxHeartbeats 4060000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Treehunter Sittella Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
theorem cover {a b c s : Side} {i j : Fin 3}
    (m : mode a b=some i) (n : mode c b=some j)
    (e : ¬ Meet a b c) (u : On b s none) : On b s (some i) ∨ On b s (some j) := by
  cases a with
  | one u => contradiction
  | omitOne t₁ =>
    cases b with
    | one v => contradiction
    | omitOne v =>
      cases c with
      | one w => contradiction
      | omitOne w =>
        revert m n e
        cases s with
        | one l | omitOne l => revert i j t₁ v w l;decide +kernel

theorem separate (h : CometCore.Twice L) (v : Gate L x a b p k) (w : Gate L x c b r k)
    (t : Stop a b c k) (l : Mark p s x) (m : s∈L)
    (ap : a≠p) (bp : b≠p) (cp : c≠p)
    (as' : a≠s) (bs : b≠s) (cs : c≠s) : False := by
  obtain ⟨i,y,d,f,e,n,z,g⟩ := v
  obtain ⟨j,o,_,q,_,u,c0,c1⟩ := w
  have a1 := side_test l d
  rw [← e] at a1
  have a2 := z.2.2.1
  rcases cover f q t a1 with b1|b1
  · rw [e] at b1
    exact leftover h n z a2 m ap bp as' bs (g p s l b1)
  rw [e] at b1
  exact leftover h u c0 a2 m cp bp cs bs (c1 p s l b1)

end Ternary.Chukar
