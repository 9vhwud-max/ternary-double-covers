import Ternary.GroundlarkOne

/-! A pivot between two pages forces physical disjointness of the third leaf. -/
namespace Ternary.Titmouse
open Lower Chart
set_option maxHeartbeats 4140000
set_option maxRecDepth 4146

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Emeraldtoucan Firetail Marshwren Paintedfinch Rosybill Chukar Treehunter Sittella Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
variable {F H K : Box d → Box d → Nat} {n : Nat}
theorem leaf {a b c t : Side} {i : Fin 3}
    (m : mode a c=some i) (j : On a b none) (k : ¬On a b (some i))
    (u : On c b none) (w : On a t none) (z : ¬On a t (some i))
    (g : On b t none) : ¬Touch t c := by
  cases a with
  | one v => contradiction
  | omitOne v =>
    cases c with
    | one l => contradiction
    | omitOne l =>
      revert m j k u w z g
      cases b with
      | one h | omitOne h =>
        cases t with
        | one f | omitOne f => revert i v l h f;decide +kernel

theorem apart (g : Three L x F a b c) (q : Four L x F a r b t)
    (v : Pivot L x a c r) : ¬Can t c ∧ ¬Can t r := by
  obtain ⟨j,i,y,w,m,e,_,z,k⟩ := v
  have G := g.rest.graph
  have i1 := off_tri g q.rs
  have i2 := off_tri g (G.rev q.ur)
  have l1 : Mark a b x := g.ab.2.2
  have l2 : Mark c b x := mark_rev g.bc.2.2
  have l3 := G.mark (G.rev q.ur)
  have l4 := G.mark q.tu
  have a1 : ¬On (axis a j) (axis b j) (some i) := by
    intro u
    have f := z.2.2.2.2.2.2.2 b g.bc.1 g.diff.1 (Ne.symm g.diff.2.1) (.inl (k _ _ l1 u))
    exact i1.2.1 f.symm
  have a2 : ¬On (axis a j) (axis t j) (some i) := by
    intro u
    have f := z.2.2.2.2.2.2.2 t q.ur.1 (Ne.symm i2.1) (Ne.symm i2.2.2) (.inl (k _ _ l3 u))
    exact q.su f.symm
  have s := leaf m (side_test l1 w) a1 (side_test l2 w) (side_test l3 w) a2 (side_test l4 w)
  exact ⟨fun f => s (common f j),fun f => s (by rw [e];exact common f j)⟩

end Ternary.Titmouse
