import Ternary.HalfcollarRows

/-! A two-box representation at a chosen coordinate, keeping order only up to exchange. -/
namespace Ternary.Rivertern
open Lower Chart
set_option maxHeartbeats 4850000
set_option maxRecDepth 4856

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}
open Gouldian Active
open Parrotfinch
open Jackalhawk
open Crestedhawk
open Yellowcrown
variable {i : Fin (d+1)} {l m n r : Box (d+1)}

open Tuftbill
variable {w : Side} {f : Box d}
open Leaflove
open Halfcollar

/-- The factorisation of a physical product at slot i. -/
def Term (i : Fin (d+1)) (l : Box (d+1)) (s : Side) (a : Box d) :=
  ∀ (j : Fin 3) (p : Point d), hit l (extendAt p i j)=s.hit j*hit a p

def Form (i : Fin (d+1)) (l m : Box (d+1)) (s : Side) (a : Box d) (t : Side) (b : Box d) :=
  (Term i l s a ∧ Term i m t b) ∨ (Term i m s a ∧ Term i l t b)

def SumBox (a b c : Box d) := ∀ p, (hit a p+hit b p)%2=hit c p

theorem at_slot (l : Box (d+1)) (i : Fin (d+1)) :
    Term i l (axis l i) (shrink l i) := fun j p => Roughleg.extension_hit l p i j

theorem Term.agree (e : Term i l s a) (g : Term i n s c) (h : ∀ p, hit a p=hit c p) :
    ∀ q, hit l q=hit n q := by
  intro q
  obtain ⟨p,j,rfl⟩ := peel i q
  rw [e,g,h]

theorem Term.replace (e : Term i l s a) (h : ∀ p, hit a p=hit c p) : Term i l s c := by
  intro j p
  rw [e,h]

theorem Form.reverse (e : Form i l m s a t b) : Form i m l s a t b := e.symm

theorem Form.mass (e : Form i l m s a t b) (j : Fin 3) (p : Point d) :
    tally [l,m] (extendAt p i j)=s.hit j*hit a p+t.hit j*hit b p := by
  change hit l _+(hit m _+0)=_
  rcases e with ⟨x,y⟩|⟨x,y⟩
  · rw [x,y,Nat.add_zero]
  · rw [x,y,Nat.add_zero,Nat.add_comm]

theorem Form.witness (e : Form i l m s a t b) :
    ∃ x∈[l,m], Term i x s a := by
  rcases e with ⟨x,y⟩|⟨x,y⟩
  · exact ⟨l,by simp,x⟩
  · exact ⟨m,by simp,x⟩

theorem Form.relabel (e : Form i l m s a t b) (h : ∀ p, hit a p=hit c p) :
    Form i l m s c t b := by
  rcases e with ⟨x,y⟩|⟨x,y⟩
  · exact .inl ⟨x.replace h,y⟩
  · exact .inr ⟨x.replace h,y⟩

end Ternary.Rivertern
