import Ternary.CrestedhawkDistinct

/-! A mask rule for any three groups at an all-pair head, using a common parity partition. -/
namespace Ternary.Yellowcrown
open Lower Chart
set_option maxHeartbeats 4810000
set_option maxRecDepth 4816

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

/-- Edge cells account for the difference between the tally and its low bit. -/
theorem bits (h : ∀ p, tally A p≤2) : ∃ X : List (Box d),
    X.length=CometInd.edges A ∧ ∀ p, 2*tally X p+tally A p%2=tally A p := by
  obtain ⟨X,w,f⟩ := edge_cells A
  refine ⟨X,w,?_⟩
  intro p
  have g := f p
  have r := h p
  rcases (show tally A p=0 ∨ tally A p=1 ∨ tally A p=2 by omega) with e|e|e <;>
    rw [e] at g ⊢ <;> omega

theorem triad_length (A B C : List (Box d)) :
    (triad A B C).length=A.length+B.length+C.length := by
  rw [triad,List.length_append,List.length_append,lift_length,lift_length,lift_length,
    Nat.add_assoc]

/-- At each tail mask cover all three head letters, using two proper sides. -/
def blanket (A : List (Box d)) :=
  Nightowl.lift (.one 0) A ++ Nightowl.lift (.omitOne 0) A

theorem full_letter (A : List (Box d)) (i : Fin 3) (p : Point d) :
    tally (blanket A) (i,p)=tally A p := by
  have w : tally (blanket A) (i,p)=tally (Nightowl.lift (.one 0) A) (i,p)+
      tally (Nightowl.lift (.omitOne 0) A) (i,p) := Ploverling.plus (d:=d+1) _ _ (fun b => hit b (i,p))
  rw [w,pin_mass,pin_mass,←Nat.add_mul]
  have k : (Side.one 0).hit i+(Side.omitOne 0).hit i=1 := by clear w;revert i;decide +kernel
  rw [k,Nat.one_mul]

theorem payout (h : CometCore.Twice (triad A B C)) {N : List (Box d)}
    (f : ∀ p, tally A p%2=tally N p) :
    Pay (triad A B C) (2*N.length+CometInd.edges A+CometInd.edges B+CometInd.edges C) := by
  have c (p) := colours h p
  obtain ⟨X,i,g⟩ := bits (A:=A) (fun p => by have := c p;omega)
  obtain ⟨Y,j,k⟩ := bits (A:=B) (fun p => by have := c p;omega)
  obtain ⟨Z,l,m⟩ := bits (A:=C) (fun p => by have := c p;omega)
  refine ⟨blanket N++triad X Y Z,?_,?_⟩
  · rw [List.length_append,blanket,List.length_append,lift_length,lift_length,triad_length]
    omega
  rintro ⟨v,p⟩
  have u : tally (blanket N++triad X Y Z) (v,p)=tally (blanket N) (v,p)+
      tally (triad X Y Z) (v,p) := Ploverling.plus (d:=d+1) _ _ (fun b => hit b (v,p))
  rw [u,full_letter,at_point,at_point]
  have := common_parity h p
  have := g p
  have := k p
  have := m p
  have := f p
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with e|e|e <;> subst v <;> simp [Side.hit] <;> omega

end Ternary.Yellowcrown
