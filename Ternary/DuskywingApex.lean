import Ternary.ForktailPin

/-! Clean edges have the same third box throughout each component. -/
namespace Ternary.Duskywing
open Lower Chart
set_option maxHeartbeats 3780000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Hawkowl Forktail
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
def Apex (L : List (Box d)) (b c a : Box d) (x : Window d) :=
  b∈L ∧ c∈L ∧ a∈L ∧ b≠c ∧ b≠a ∧ c≠a ∧ Facet b c a x ∧
  ∀ k∈L, b≠k → c≠k → Mark b k x ∨ Mark c k x → k=a

def Clean (L : List (Box d)) (b c : Box d) (x : Window d) :=
  ∃ a, Apex L b c a x

theorem tip {k : Box d} (r : Apex L b c a x) (t : Apex L b c k y)
    (p : Leads b c x y) : k=a := by
  obtain ⟨_,_,m,_,s,n,⟨_,u,v⟩,_⟩ := t
  obtain ⟨_,_,_,_,_,_,_,f⟩ := r
  exact f _ m s n (p k u v)

theorem fixed {k : Box d} (r : Apex L b c a x) (t : Apex L b c k y)
    (p : Step (plan b c) x y) : k=a := by
  rcases (joint p r.2.2.2.2.2.2.1.1).2 with j|j
  · exact tip r t j
  exact (tip t r j).symm

theorem fixed_at {k : Box d} (r : Apex L b c a x) (t : Apex L b c k x) : k=a :=
  tip r t (fun _ u _ => .inl u)

end Ternary.Duskywing
