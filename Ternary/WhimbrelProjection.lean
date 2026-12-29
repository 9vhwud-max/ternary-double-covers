import Ternary.WhimbrelLetters

/-! Recover the actual changed coordinate and its effect on every edge. -/
namespace Ternary.Whimbrel
open Lower Chart
set_option maxHeartbeats 3920000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}
def Change (b c : Box d) (x y : Window d) : Prop :=
  ∃ (f : Box d → Side) (i : Fin 3), mode (f b) (f c)=some i ∧
  (∀ p r, Can p r → Touch (f p) (f r)) ∧
  (∀ p r, Mark p r x → On (f p) (f r) none ∧ (On (f p) (f r) (some i) → Mark p r y)) ∧
  (∀ p r, Mark p r y → On (f p) (f r) (some i) ∧ (On (f p) (f r) none → Mark p r x))

theorem change_here {s t : Side} {i : Fin 3} (m : mode s t=some i) (b c : Box d)
    (x : Window d) : Change (d:=d+1) (s,b) (t,c) (none,x) (some i,x) := by
  refine ⟨Prod.fst,i,m,?_,?_,?_⟩
  · rintro ⟨l,p⟩ ⟨u,r⟩ ⟨⟨j,y⟩,h⟩
    exact touch ((Forktail.mark ..).mp h).1
  · rintro ⟨l,p⟩ ⟨u,r⟩ h
    obtain ⟨j,k⟩ := (Forktail.mark ..).mp h
    exact ⟨j,fun a => (Forktail.mark ..).mpr ⟨a,k⟩⟩
  rintro ⟨l,p⟩ ⟨u,r⟩ h
  obtain ⟨j,k⟩ := (Forktail.mark ..).mp h
  exact ⟨j,fun a => (Forktail.mark ..).mpr ⟨a,k⟩⟩

theorem change_later (e : Change b c x y) (s t : Side) (u : Cut) :
    Change (d:=d+1) (s,b) (t,c) (u,x) (u,y) := by
  obtain ⟨f,i,m,g,v,w⟩ := e
  refine ⟨fun z => f z.2,i,m,?_,?_,?_⟩
  · rintro ⟨_,p⟩ ⟨_,r⟩ ⟨⟨_,z⟩,h⟩
    exact g p r ⟨z,((Forktail.mark ..).mp h).2⟩
  · rintro ⟨l,p⟩ ⟨l',r⟩ h
    obtain ⟨j,k⟩ := (Forktail.mark ..).mp h
    exact ⟨(v p r k).1,fun a => (Forktail.mark ..).mpr ⟨j,(v p r k).2 a⟩⟩
  rintro ⟨l,p⟩ ⟨l',r⟩ h
  obtain ⟨j,k⟩ := (Forktail.mark ..).mp h
  exact ⟨(w p r k).1,fun a => (Forktail.mark ..).mpr ⟨j,(w p r k).2 a⟩⟩

end Ternary.Whimbrel
