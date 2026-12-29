import Ternary.TrillerOriented

/-! Coherence after removing marked vertices. -/
namespace Ternary.Triller
open Lower Chart
set_option maxHeartbeats 3800000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Shortwing Hawkowl Forktail Duskywing
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
def Tip (L : List (Box d)) (b c a : Box d) (x : Window d) :=
  b∈L ∧ c∈L ∧ a∈L ∧ b≠c ∧ b≠a ∧ c≠a ∧ Facet b c a x ∧
  Dark b x ∧ Dark c x ∧ Dark a x ∧
  ∀ k∈L, b≠k → c≠k → Dark k x → Mark b k x ∨ Mark c k x → k=a

def Quiet (L : List (Box d)) (b c : Box d) (x : Window d) :=
  ∃ a, Tip L b c a x

theorem same {k : Box d} (r : Tip L b c a x) (t : Tip L b c k y)
    (p : Rise b c x y) : k=a := by
  obtain ⟨_,_,m,_,s,n,⟨_,u,v⟩,_,_,w,_⟩ := t
  obtain ⟨_,_,_,_,_,_,_,_,_,_,f⟩ := r
  exact f _ m s n (p.2 _ u v w) (p.1 k u v)

theorem agree {k : Box d} (r : Tip L b c a x) (t : Tip L b c k y)
    (p : Step (plan b c) x y) : k=a := by
  rcases (oriented p r.2.2.2.2.2.2.1.1).2 with j|j
  · exact same r t j
  exact (same t r j).symm

end Ternary.Triller
