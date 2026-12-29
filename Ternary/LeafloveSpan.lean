import Ternary.TuftbillPivot

/-! Binary row spans on the three physical letters. -/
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
/-- Binary row dependence; the two integral coefficients are read modulo two. -/
def Span (u v : Side) (f : Fin 3 → Nat) :=
  ∃ a b : Nat, ∀ j, f j=(u.hit j*a+v.hit j*b)%2

def SumSide (u v s : Side) := ∀ j, (u.hit j+v.hit j)%2=s.hit j

theorem side_equal (s t : Side) (e : ∀ j, s.hit j=t.hit j) : s=t := by
  cases s <;> cases t <;> rename_i a b <;> revert a b <;> decide +kernel

theorem Span.add {f g : Fin 3 → Nat} (p : Span u w f) (q : Span u w g) :
    Span u w (fun j => (f j+g j)%2) := by
  obtain ⟨a,b,x⟩ := p
  obtain ⟨c,r,y⟩ := q
  refine ⟨a+c,b+r,fun j => ?_⟩
  dsimp only
  rw [x,y,Nat.mul_add,Nat.mul_add]
  omega

theorem alternatives (p : Span u w s.hit) : s=u ∨ s=w ∨ SumSide u w s := by
  obtain ⟨a,b,p⟩ := p
  have t (j) : s.hit j=(u.hit j*(a%2)+w.hit j*(b%2))%2 := by
    rw [p]
    rcases side_bit u j with x|x <;> rcases side_bit w j with y|y <;>
      simp only [x,y,Nat.zero_mul,Nat.one_mul] <;> omega
  rcases (show a%2=0 ∨ a%2=1 by omega) with x|x <;>
    rcases (show b%2=0 ∨ b%2=1 by omega) with y|y
  · obtain ⟨i,z⟩ := nonempty_side s
    have := t i
    rw [x,y,z] at this
    contradiction
  · apply Or.inr;apply Or.inl
    apply side_equal
    intro j
    have := t j
    rw [x,y] at this
    have := side_bit w j
    omega
  · apply Or.inl
    apply side_equal
    intro j
    have := t j
    rw [x,y] at this
    have := side_bit u j
    omega
  · right;right
    intro j
    have := t j
    simpa [x,y] using this.symm

end Ternary.Leaflove
