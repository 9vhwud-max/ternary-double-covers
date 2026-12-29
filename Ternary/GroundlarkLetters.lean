import Ternary.EmeraldtoucanDisjoint

/-! Testing a cross-polygon pivot against both diagonals of a square. -/
namespace Ternary.Groundlark
open Lower Chart
set_option maxHeartbeats 4130000
set_option maxRecDepth 4136

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Emeraldtoucan Firetail Marshwren Paintedfinch Rosybill Chukar Treehunter Sittella Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
variable {F H K : Box d → Box d → Nat} {n : Nat}
theorem letters {a r s t : Side} {i : Fin 3} (m : mode a r=some i)
    (w : On r s none) (f : ¬On r s (some i))
    (v : On a t none) (g : ¬On a t (some i))
    (z : On s t none) : ¬(Touch a s ∧ Touch r t) := by
  cases a with
  | one j => contradiction
  | omitOne j =>
    cases r with
    | one k => contradiction
    | omitOne k =>
      revert m w f v g z
      cases s with
      | one l | omitOne l =>
        cases t with
        | one n | omitOne n => revert i j k l n;decide +kernel

theorem impossible (g : Three L x F a b c) (q : Four L x F a r s t)
    (e : s≠b) (j : Pivot L x a b r) (l : Can a s) (p : Can r t) : False := by
  have v := g.rest.graph
  have e1 := off_tri g q.rs
  have e2 := off_tri g (v.rev q.ur)
  obtain ⟨k,i,y,u,m,eq,d,z,w⟩ := j
  have l1 := v.mark q.st
  have l2 := v.mark q.tu
  have l3 := v.mark (v.rev q.ur)
  have f : ¬On (axis r k) (axis s k) (some i) := by
    intro b1
    exact leftover v.cover d z q.st.1 q.st.2.1 (Ne.symm e1.1) (Ne.symm e1.2.1)
      q.rt (Ne.symm e) (w _ _ l1 b1)
  have y1 : ¬On (axis a k) (axis t k) (some i) := by
    intro b1
    have := z.2.2.2.2.2.2.2 t q.ur.1 (Ne.symm e2.1) (Ne.symm e2.2.1)
      (.inl (w _ _ l3 b1))
    exact q.su this.symm
  rw [eq] at m
  exact letters m (side_test l1 u) f (side_test l3 u) y1 (side_test l2 u)
    ⟨common l k,common p k⟩

end Ternary.Groundlark
