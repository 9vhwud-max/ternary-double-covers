import Ternary.BronzejaySlots

/-! The strict bound for six balanced templates. -/
namespace Ternary.Bronzejay
open Cycle Lift
set_option maxHeartbeats 7610000
set_option maxRecDepth 7616

open Rustywing (Hue)
open Amberwing (tag)
open Waterjay (coord MatrixAt)
open Rainjay (alt away alternatives)
open Limetail (distinct banned)
open Swiftjay (spot cell)
open Snowjay (word)
variable {d k : Nat}
open Clayjay (Thin Block Avoid)
open Stonjay (projection)
open Birchjay (Sparse Distinguished)
open Marshjay (Colors)
open Rushjay (Cap)
open Wrenjay (Sees Separates)
open Shalejay (all_squares)
open Acornjay (Triple)

theorem pair_only {w : Six → Hue} (h : Twice w) (a : Hue) :
    ∃ u v, u≠v ∧ ∀ t, w t=a ↔ t=u ∨ t=v := by
  obtain ⟨u,v,n,p,q⟩ := h a
  refine ⟨u,v,n,?_⟩
  intro t
  constructor
  · intro g
    by_cases m : t=u
    · exact Or.inl m
    by_cases l : t=v
    · exact Or.inr l
    exact (no_three h n (Ne.symm m) (Ne.symm l) (p.trans q.symm) (p.trans g.symm)).elim
  rintro (rfl|rfl)
  · exact p
  exact q

theorem cap {W : Atlas d} {L : List (Box d)} (u : Uses L W) (w : Balanced W) :
    Cap L := by
  intro i a
  obtain ⟨p,q,_,t⟩ := pair_only (w i) a
  refine ⟨W p,W q,?_⟩
  intro b j f
  obtain ⟨s,e⟩ := u b j
  rw [e] at f ⊢
  rcases (t s).mp f with rfl|rfl
  · exact Or.inl rfl
  exact Or.inr rfl

theorem strict {W : Atlas d} {L : List (Box d)} (u : Uses L W) (w : Balanced W)
    (h : Double L) : 2^d<L.length :=
  Acornjay.strict (cap u w) h

end Ternary.Bronzejay
