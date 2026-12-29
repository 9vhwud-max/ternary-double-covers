import Ternary.WryneckClique

/-! A common-key list descends to exactly the pair dimension of the centre. -/
namespace Ternary.Orangechat
open Lower Chart
set_option maxHeartbeats 4710000
set_option maxRecDepth 4716

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola Forktail Stoneturner Saltator Frogmouth
variable {d : Nat} {x y : Window d} {a b c : Box d} {L A B : List (Box d)}
variable {s t : Side} {u : Cut} {k : Nat}
open Chart.Step Mangotree Duskywing Coppersmith Crestedlark Turnstone
open Redhead
open Velvetwing
open Mountainjay
open Pochard
open Redshank
open Heronbill
variable {M : List (Box d)}
open Quailthrush
open Ploverling
variable {C N : List (Box d)}
open Coucal
open Barnowl
open Whitecap
open Longclaw
open Weaverbird
open Waterpipit
open Beecreeper
open Treefinch
open Honeyguide
open Sunangel
open Wryneck
/-- Delete exactly the fixed singleton slots, keeping all pair slots, even idle ones. -/
theorem chart (b : Box d) :
    ∃ k, k=pairs b ∧ ∃ (f : Box d → Box k) (g : Point k → Point d),
      ∀ a, key a=key b → Wall.AllPair (f a) ∧ ∀ p, hit (f a) p=hit a (g p) := by
  induction d with
  | zero => exact ⟨0,rfl,id,id,fun _ _ => ⟨trivial,fun _ => rfl⟩⟩
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨k,e,f,g,t⟩ := ih b
    cases s with
    | one i =>
      refine ⟨k,e,fun a => f a.2,fun p => (i,g p),?_⟩
      rintro ⟨l,a⟩ v
      obtain ⟨x,y⟩ := Prod.mk.inj v
      obtain ⟨u,w⟩ := t a y
      have h : l=.one i := by cases l <;> simp [kind] at x <;> simp [*]
      subst l
      exact ⟨u,fun p => by simpa [hit,Side.hit] using w p⟩
    | omitOne i =>
      refine ⟨k+1,by rw [e];rfl,fun a => (a.1,f a.2),fun p => (p.1,g p.2),?_⟩
      rintro ⟨l,a⟩ v
      obtain ⟨x,y⟩ := Prod.mk.inj v
      obtain ⟨u,w⟩ := t a y
      cases l with
      | one j => contradiction
      | omitOne j =>
        refine ⟨u,?_⟩
        rintro ⟨r,p⟩
        exact congrArg ((Side.omitOne j).hit r * ·) (w p)

theorem transfer (h : CometCore.Twice L) (q : ∀ a∈L, key a=key b) :
    ∃ k, k=pairs b ∧ ∃ G : List (Box k),
      Elm.Pure G ∧ CometCore.Twice G ∧ G.length=L.length := by
  obtain ⟨k,e,f,g,t⟩ := chart b
  refine ⟨k,e,L.map f,?_,?_,List.length_map _⟩
  · intro a w
    obtain ⟨c,u,rfl⟩ := List.mem_map.mp w
    exact (t c (q c u)).1
  intro p
  have z : tally (L.map f) p=tally L (g p) := by
    change total (L.map f) (fun c => hit c p)=total L (fun c => hit c (g p))
    have v : total (L.map f) (fun c => hit c p)=total L (fun c => hit (f c) p) := by
      simp [total,Function.comp_def]
    rw [v]
    exact Sittella.sum_eq (fun c u => (t c (q c u)).2 p)
  rw [z]
  exact h _

end Ternary.Orangechat
