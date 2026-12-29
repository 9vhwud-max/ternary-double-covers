import Ternary.LeafloveSpan

/-! An arbitrary two-product representation spans both of the independent first factors. -/
namespace Ternary.Leaflove
open Lower Chart
set_option maxHeartbeats 4830000
set_option maxRecDepth 4836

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
/-- A rank-two signal in the rows of an arbitrary product decomposition. -/
def Same (s : Side) (a : Box d) (t : Side) (b : Box d)
    (u : Side) (c : Box d) (w : Side) (e : Box d) :=
  ∀ (j : Fin 3) (p : Point d),
    (s.hit j*hit a p+t.hit j*hit b p)%2=(u.hit j*hit c p+w.hit j*hit e p)%2

theorem Same.reverse_first (q : Same s a t b u c w f) : Same t b s a u c w f := by
  intro j p
  rw [Nat.add_comm (t.hit j*hit b p),q]

theorem Same.reverse_last (q : Same s a t b u c w f) : Same s a t b w f u c := by
  intro j p
  rw [Nat.add_comm (w.hit j*hit f p),q]

theorem first_row (q : Same s a t b u c w f) (j : ¬∀ p, hit a p=hit b p) :
    Span u w s.hit := by
  have single (p) (x : hit a p=1) (y : hit b p=0) : Span u w s.hit := by
    refine ⟨hit c p,hit f p,fun i => ?_⟩
    rw [←q,x,y]
    have := side_bit s i
    omega
  by_cases k : ∃ p, hit a p=1 ∧ hit b p=0
  · obtain ⟨p,x,y⟩ := k
    exact single p x y
  have more (p) : hit a p≤hit b p := by
    have n : ¬(hit a p=1 ∧ hit b p=0) := fun r => k ⟨p,r⟩
    have := CometCore.hitBit a p
    have := CometCore.hitBit b p
    omega
  have r : ∃ p, hit a p=0 ∧ hit b p=1 := by
    apply Classical.byContradiction
    intro g
    apply j
    intro p
    have n : ¬(hit a p=0 ∧ hit b p=1) := fun z => g ⟨p,z⟩
    have := CometCore.hitBit a p
    have := CometCore.hitBit b p
    have := more p
    omega
  obtain ⟨p,x,y⟩ := r
  obtain ⟨v,g⟩ := pin a
  have l : hit b v=1 := by have := more v;have := CometCore.hitBit b v;omega
  have h : Span u w t.hit := by
    refine ⟨hit c p,hit f p,fun i => ?_⟩
    rw [←q,x,y]
    have := side_bit t i
    omega
  have m : Span u w (fun i => (s.hit i+t.hit i)%2) := by
    refine ⟨hit c v,hit f v,fun i => ?_⟩
    rw [←q,g,l,Nat.mul_one,Nat.mul_one]
  have z : (fun i => ((s.hit i+t.hit i)%2+t.hit i)%2)=s.hit := by
    funext i
    have := side_bit s i
    omega
  have := m.add h
  rwa [z] at this

end Ternary.Leaflove
