import Ternary.TrumpeterGaps

/-! The apex is one of two neighbours and rules out a physical chord. -/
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
theorem forward (h : CometCore.Twice L) (v : Five L x) (k : Ring L x a b c r s)
    (n : Thin L y) (z : Apex L a b p y) (w : Near (plan a b) x y) : Change a b x y := by
  rcases w with rfl|e
  · have := v.2
    have := n.2
    omega
  exact (orient e k.2.1).resolve_right (no_lift h v k n z)

theorem location (h : CometCore.Twice L) (v : Five L x) (k : Ring L x a b c r s)
    (u : Hint L x a b p) : p=s ∨ p=c := by
  obtain ⟨y,m,n,z⟩ := u
  have w := forward h v k n z m
  obtain ⟨_,_,g,_,i,j,q,_⟩ := z
  rcases w.agree q with e|e
  · exact .inl ((k.nearby v g e).resolve_left (Ne.symm j))
  exact .inr ((k.turn.nearby v g e).resolve_right (Ne.symm i))

theorem absent (h : CometCore.Twice L) (v : Five L x) (k : Ring L x a b c r s)
    (u : Hint L x a b s) : ¬(Can a c ∧ Can a r) := by
  obtain ⟨y,m,n,z⟩ := u
  have w := forward h v k n z m
  have f := (gaps h v k n z).2
  have j := k.back.chord v
  have g : ¬Mark b c y := by
    intro g
    have a1 := (k.different v).2.1
    have b1 := (k.turn.different v).1
    have t := z.2.2.2.2.2.2.2 _ k.inside.2.2.1 a1 b1 (.inr g)
    exact (k.turn.turn.different v).2.1 t
  obtain ⟨_,_,b1,c1,r1,_⟩ := k
  exact collide w b1 c1 (mark_rev r1) g (fun q => f (mark_rev q))
    z.2.2.2.2.2.2.1.2.2 (fun t => Nat.zero_ne_one (j.symm.trans t))

end Ternary.Trumpeter
