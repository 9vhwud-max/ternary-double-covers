import Ternary.TrumpeterHints

/-! Raising the triangle to a pentagon cannot start at the star. -/
namespace Ternary.Trumpeter
open Lower Chart
set_option maxHeartbeats 3930000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}
theorem gaps (h : CometCore.Twice L) (v : Five L x) (k : Ring L x a b c r s)
    (n : Thin L y) (z : Apex L a b p y) : ¬Mark c r y ∧ ¬Mark r s y := by
  obtain ⟨_,_,u,w,g⟩ := k.inside
  obtain ⟨_,ac,ar,ax⟩ := k.different v
  obtain ⟨bc,br,bs,_⟩ := k.turn.different v
  exact ⟨leftover h n z u w ac bc ar br,leftover h n z w g ar br ax bs⟩

theorem no_lift (h : CometCore.Twice L) (v : Five L x) (k : Ring L x a b c r s)
    (n : Thin L y) (z : Apex L a b p y) (w : Change a b y x) : False := by
  obtain ⟨f,g⟩ := gaps h v k n z
  obtain ⟨_,_,u,_,t⟩ := k.inside
  obtain ⟨_,ac,_,ax⟩ := k.different v
  obtain ⟨bc,_,bs,_⟩ := k.turn.different v
  have l := k.chord v
  have m := k.back.chord v
  obtain ⟨_,_,j,r1,r2,s1⟩ := k
  obtain ⟨_,_,_,_,_,_,⟨_,i,o⟩,e⟩ := z
  rcases w.gap j r1 r2 s1 f g with y|y
  · have eq := e _ u ac bc (.inr y)
    subst p
    have d := w.carryover j i
    exact Nat.zero_ne_one (l.symm.trans d)
  have eq := e _ t ax bs (.inl (mark_rev y))
  subst p
  have d := w.rev.carryover (mark_rev s1) o
  exact Nat.zero_ne_one (m.symm.trans d)

end Ternary.Trumpeter
