import Ternary.TrumpeterLocation

/-! Each ambiguous edge rules out the preceding two ambiguous edges. -/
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
theorem Hint.reach (u : Hint L x a b p) : Can a p :=
  let ⟨y,_,_,z⟩ := u
  ⟨y,z.2.2.2.2.2.2.1.2.1⟩

theorem two_tips (h : CometCore.Twice L) (v : Five L x) (k : Ring L x a b c r s)
    (u : Clash L x a b) : Hint L x a b s ∧ Hint L x a b c := by
  obtain ⟨p,t,m,n,e⟩ := u
  rcases location h v k m with rfl|rfl <;> rcases location h v k n with f|f
  · exact False.elim (e f.symm)
  · subst t;exact ⟨m,n⟩
  · subst t;exact ⟨n,m⟩
  exact False.elim (e f.symm)

theorem constraint (h : CometCore.Twice L) (v : Five L x) (k : Ring L x a b c r s)
    (u : Clash L x a b) : Can a c ∧ ¬Can a r := by
  obtain ⟨j,l⟩ := two_tips h v k u
  exact ⟨l.reach,fun t => absent h v k j ⟨l.reach,t⟩⟩

theorem excluded (h : CometCore.Twice L) (v : Five L x) (k : Ring L x a b c r s)
    (u : Clash L x a b) : ¬Clash L x s a ∧ ¬Clash L x r s := by
  have f := (constraint h v k u).2
  refine ⟨fun z => f (constraint h v k.back.turn z.rev).1,?_⟩
  intro t
  obtain ⟨y,z⟩ := (constraint h v k.turn.turn.turn t).1
  exact f ⟨y,mark_rev z⟩

end Ternary.Trumpeter
