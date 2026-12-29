import Ternary.LeafloveExtract

/-! Three possible pairs of sides up to swapping. -/
namespace Ternary.Halfcollar
open Lower Chart
set_option maxHeartbeats 4840000
set_option maxRecDepth 4846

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

theorem unique_sum (x : SumSide s t u) (y : SumSide s t w) : u=w :=
  side_equal _ _ (fun j => (x j).symm.trans (y j))

theorem reverse_sum (x : SumSide s t u) : SumSide t s u := by
  intro j
  rw [Nat.add_comm,x]

theorem rotate_sum (x : SumSide s t u) : SumSide s u t := by
  intro j
  have := x j
  have := side_bit t j
  omega

/-- Order a second representation by putting the common side first. -/
def Ordered (s t u w : Side) :=
  (u=s ∧ w=t) ∨ (u=s ∧ SumSide s t w) ∨ (u=t ∧ SumSide s t w)

theorem ordered (q : Same s a t b u c w f) (n : s≠t) (r : ¬∀ p, hit a p=hit b p) :
    Ordered s t u w ∨ Ordered s t w u := by
  have k : ¬∀ p, hit b p=hit a p := fun h => r fun p => (h p).symm
  rcases alternatives (first_row q r) with x|x|x <;>
    rcases alternatives (first_row q.reverse_first k) with y|y|y
  · exact False.elim (n (x.trans y.symm))
  · exact .inl (.inl ⟨x.symm,y.symm⟩)
  · subst s; exact .inl (.inr (.inl ⟨rfl,rotate_sum y⟩))
  · exact .inr (.inl ⟨x.symm,y.symm⟩)
  · exact False.elim (n (x.trans y.symm))
  · subst s; exact .inr (.inr (.inl ⟨rfl,rotate_sum (reverse_sum y)⟩))
  · subst t; exact .inl (.inr (.inr ⟨rfl,reverse_sum (rotate_sum x)⟩))
  · subst t; exact .inr (.inr (.inr ⟨rfl,reverse_sum (rotate_sum (reverse_sum x))⟩))
  · exact False.elim (n (unique_sum x y))

end Ternary.Halfcollar
