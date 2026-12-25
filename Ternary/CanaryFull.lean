import Ternary.CanaryCases

/-! Test all eleven intervals when only one slot is tight. -/
namespace Ternary.Canary
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Albatross (label labelled card1 card2 price Join bound totalOK rest)
open Spruce (Rib)
variable {p q x y z : Seat}
open Albatross (between between_use)

def standard (t : Seat) :=
  decide (46≤bill t ∧ bill t%8=6) && legal t

theorem Real.standard_ok (r : Real x) : standard x=true := by
  obtain ⟨e,h⟩ := r.start
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),r.good⟩

def continuation (p q x : Seat) :=
  between p.n q.n x.n fun n =>
  between p.x.a q.x.a x.x.a fun a =>
  between p.x.b q.x.b x.x.b fun b =>
  between p.x.c q.x.c x.x.c fun c =>
  between p.x.d q.x.d x.x.d fun d =>
  between p.x.e q.x.e x.x.e fun e =>
  between p.x.f q.x.f x.x.f fun f =>
  between p.x.g q.x.g x.x.g fun g =>
  between p.x.h q.x.h x.x.h fun h =>
  between p.x.i q.x.i x.x.i fun i =>
  between p.x.j q.x.j x.x.j fun j =>
  let y := Seat.mk n ⟨a,b,c,d,e,f,g,h,i,j⟩
  standard y && standard (tail p q x y)

def full (p q : Seat) := (shortlist p q).any (continuation p q)

theorem Meet.extend (m : Meet p q x y z) (v : Real y) (w : Real z) :
    continuation p q x=true := by
  have t := m.recover
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := m.inside
  unfold continuation
  refine between_use m.points ?_
  refine between_use a ?_
  refine between_use b ?_
  refine between_use c ?_
  refine between_use d ?_
  refine between_use e ?_
  refine between_use f ?_
  refine between_use g ?_
  refine between_use h ?_
  refine between_use i ?_
  refine between_use j ?_
  change (standard y && standard (tail p q x y))=true
  rw [t,v.standard_ok,w.standard_ok]; rfl

theorem Meet.run (m : Meet p q x y z)
    (a : Real x) (b : Real y) (c : Real z) (e : bill x=46) : full p q=true :=
  List.any_eq_true.mpr ⟨_,m.best a e,m.extend b c⟩

theorem Passage.full_ok (h : Passage p q) (e : paid p q<162) : full p q=true := by
  obtain ⟨x,y,z,m,a,b,c⟩ := h
  have t := m.total; unfold paid at e
  obtain ⟨_,_⟩ := a.start; obtain ⟨_,_⟩ := b.start; obtain ⟨_,_⟩ := c.start
  by_cases u : bill x=46
  · exact m.run a b c u
  by_cases v : bill y=46
  · exact m.turn.run b c a v
  exact m.turn.turn.run c a b (by omega)

end Ternary.Canary
