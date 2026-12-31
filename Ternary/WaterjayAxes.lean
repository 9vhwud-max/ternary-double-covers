import Ternary.ArchwingExtremes

/-! Access tag projections of two arbitrary coordinates. -/
namespace Ternary.Waterjay
open Cycle Lift
set_option maxHeartbeats 6990000
set_option maxRecDepth 6996

open Rustywing (Hue)
open Amberwing Dawnfinch Emberjay
variable {d k : Nat}
open Treejay
open Nightsun
open Firelark
open Nightjay
open Thistlejay
open Archwing

def coord {α : Type} : {n : Nat} → Word α n → Fin n → α
  | 0,_,i => Fin.elim0 i
  | _+1,w,i => Fin.cases w.1 (fun j => coord w.2 j) i

theorem first {α : Type} (w : Word α (d+1)) : coord w 0=w.1 := by
  simp [coord]

theorem next {α : Type} (w : Word α (d+1)) (j : Fin d) :
    coord w j.succ=coord w.2 j := by
  simp [coord]

def Full (P : Family d) (i : Fin d) :=
  ∀ a : Hue, ∃ b, P b ∧ tag (coord b i)=a

def Fits (A : Chart d) (P : Family d) :=
  ∀ i : Fin d, (∀ b, P b → Dawnfinch.valid (coord A i) (coord b i)) ∧
    (coord A i=none → Full P i)

theorem full_tail (P : Family (d+1)) (i : Fin d) :
    Full (tails P) i ↔ Full P i.succ := by
  constructor
  · intro f a
    obtain ⟨b,⟨s,t⟩,u⟩ := f a
    exact ⟨(s,b),t,u⟩
  intro f a
  obtain ⟨⟨s,b⟩,t,u⟩ := f a
  exact ⟨b,⟨s,t⟩,u⟩

theorem fits_tail {P : Family (d+1)} {A : Chart (d+1)} (f : Fits A P) :
    Fits A.2 (tails P) := by
  intro i
  obtain ⟨p,q⟩ := f i.succ
  rw [next] at q
  refine ⟨?_,fun h => (full_tail _ _).mpr (q h)⟩
  rintro b ⟨s,t⟩
  have m := p (s,b) t
  exact m

end Ternary.Waterjay
