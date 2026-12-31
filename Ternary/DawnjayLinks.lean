import Ternary.FirejayBook

/-! Link conditions use only observed side pairs in the original family. -/
namespace Ternary.Dawnjay
open Cycle Lift
set_option maxHeartbeats 7280000
set_option maxRecDepth 7286

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total Flag Chart)
open Waterjay (coord)
open Emberjay Treejay
open Nightsun (Family Marked tails forget Under)
variable {d k : Nat}
open Firejay

/-- A single matrix transports a pending tag displacement to a later coordinate. -/
def Edge (v : Hue → Int) (q : Query) (R : Hue → Side → Prop) :=
  ∃ Q : Hue → Hue → Int, Centered Q ∧
    ∀ a s, R a s → dot (Q a) s=v a*(sign s*q.step (tag s))

def Links (v : Hue → Int) (A : Book d) (r : Chart d) (R : Marked d) :=
  ∀ i : Fin d, Edge v ((coord A i).test (coord r i))
    (fun a s => ∃ b, R a b ∧ coord b i=s)

def sidePair (P : Family d) (i j : Fin d) (a : Hue) (s : Side) :=
  ∃ b, P b ∧ tag (coord b i)=a ∧ coord b j=s

def Local (A : Book d) (r : Chart d) (P : Family d) :=
  ∀ i j, i<j → Edge ((coord A i).test (coord r i)).step
    ((coord A j).test (coord r j)) (sidePair P i j)

def mark (P : Family (d+1)) : Marked d := fun a b => ∃ s, tag s=a ∧ P (s,b)

theorem first {A : Book (d+1)} {r : Chart (d+1)} {P : Family (d+1)}
    (h : Local A r P) :
    Links (A.1.test r.1).step A.2 r.2 (mark P) := by
  intro i
  obtain ⟨Q,m,p⟩ := h 0 i.succ (Fin.succ_pos _)
  refine ⟨Q,m,?_⟩
  rintro a s ⟨b,⟨t,u,w⟩,e⟩
  exact p a s ⟨(t,b),w,u,e⟩

theorem later {A : Book (d+1)} {r : Chart (d+1)} {P : Family (d+1)}
    (h : Local A r P) : Local A.2 r.2 (tails P) := by
  intro i j n
  obtain ⟨Q,m,p⟩ := h i.succ j.succ (Fin.succ_lt_succ_iff.mpr n)
  refine ⟨Q,m,?_⟩
  rintro a s ⟨b,⟨t,w⟩,u,e⟩
  exact p a s ⟨(t,b),w,u,e⟩

end Ternary.Dawnjay
