import Ternary.WaterjayPlan

/-! Link every later coordinate to a marked tag. -/
namespace Ternary.Leafjay
open Cycle Lift
set_option maxHeartbeats 7000000
set_option maxRecDepth 7006

open Rustywing (Hue)
open Amberwing Dawnfinch Emberjay
variable {d k : Nat}
open Treejay
open Nightsun
open Firelark
open Nightjay
open Thistlejay
open Archwing
open Waterjay

def LinkedAt (A : Chart d) (R : Marked d) :=
  ∀ i : Fin d, coord A i=none →
    ∃ Q : Hue → Hue → Int, Centered Q ∧
      ∀ a b, R a b → dot (Q a) (coord b i)=sign (coord b i)

theorem links {A : Chart d} {R : Marked d} (p : LinkedAt A R) :
    Links A R := by
  induction d with
  | zero => trivial
  | succ d ih =>
    constructor
    · intro k
      obtain ⟨Q,c,t⟩ := p 0 (by rw [first]; exact k)
      refine ⟨Q,c,?_⟩
      intro a s b u
      have z := t a (s,b) u
      exact z
    apply ih
    intro i e
    obtain ⟨Q,c,t⟩ := p i.succ (by rw [Waterjay.next]; exact e)
    refine ⟨Q,c,?_⟩
    rintro a b ⟨s,u⟩
    have z := t a (s,b) u
    exact z

theorem first_links {A : Chart (d+1)} {P : Family (d+1)} (f : Fits A P)
    (h : Local P) : Links A.2 (track A.1 P) := by
  apply links
  intro i e
  by_cases j : A.1=none
  · obtain ⟨Q,c,t⟩ := h 0 i.succ (Fin.succ_pos _)
      ((f 0).2 (by rw [first]; exact j)) ((f i.succ).2 (by rw [Waterjay.next]; exact e))
    refine ⟨Q,c,?_⟩
    rintro a b ⟨_,s,rfl,v⟩
    have z := t (s,b) v
    exact z
  exact ⟨fun _ _ => 0,fun _ => rfl,fun _ _ u => (j u.1).elim⟩

end Ternary.Leafjay
