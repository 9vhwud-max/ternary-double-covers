import Ternary.GyrfalconPin

/-! Only ambiguous incidences cost anything at a pentagon. -/
namespace Ternary.Gyrfalcon
open Lower Chart
set_option maxHeartbeats 3940000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}
def Target (L : List (Box d)) (a b : Box d) (x : Window d) : Prop :=
  Mark a b x ∧ Thin L x

def Charge (L : List (Box d)) (a b : Box d) (x : Window d) : Prop :=
  Mark a b x ∧ ¬Thin L x ∧ (Five L x → Clash L x a b)

theorem disjoint (z : Target L a b x) : ¬Charge L a b x := fun v => v.2.1 z.2

theorem near_mark (l : Near (plan a b) x y) (m : Mark a b y) : Mark a b x := by
  rcases l with rfl|e
  · exact m
  exact (joint (Hawkowl.reverse e) m).1

theorem free (z : ¬Charge L a b x) (m : Mark a b x) :
    Thin L x ∨ Five L x ∧ ¬Clash L x a b := by
  by_cases n : Thin L x
  · exact .inl n
  have v : Five L x := Classical.byContradiction fun t => z ⟨m,n,fun k => False.elim (t k)⟩
  exact .inr ⟨v,fun t => z ⟨m,n,fun _ => t⟩⟩

theorem agree_near (j : Apex L a b p x) (l : Near (plan a b) x y)
    (w : Apex L a b r y) : r=p := by
  rcases l with rfl|e
  · exact fixed_at j w
  exact fixed j w e

end Ternary.Gyrfalcon
