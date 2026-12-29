import Ternary.JackalhawkReduction

/-! Group entries by the omitted letter of the head. -/
namespace Ternary.Crestedhawk
open Lower Chart
set_option maxHeartbeats 4800000
set_option maxRecDepth 4806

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

/-- Three colours at the front. -/
def triad (A B C : List (Box d)) :=
  Nightowl.lift (.omitOne 0) A ++
   (Nightowl.lift (.omitOne 1) B ++ Nightowl.lift (.omitOne 2) C)

theorem separate (e : orders G none=0) :
    ∃ A B C : List (Box d), G.Perm (triad A B C) := by
  induction G with
  | nil => exact ⟨[],[],[],.refl _⟩
  | cons b G ih =>
    rw [next_order] at e
    obtain ⟨A,B,C,t⟩ := ih (by omega)
    have m : val b.1 none=0 := by omega
    obtain ⟨s,a⟩ := b
    change val s none=0 at m
    cases s with
    | one j => contradiction
    | omitOne i =>
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with y|y|y <;> subst i
      · exact ⟨a::A,B,C,t.cons _⟩
      · refine ⟨A,a::B,C,(t.cons _).trans ?_⟩
        exact (List.perm_middle (l₁:=Nightowl.lift (.omitOne 0) A)
          (l₂:=Nightowl.lift (.omitOne 1) B ++ Nightowl.lift (.omitOne 2) C)).symm
      refine ⟨A,B,a::C,(t.cons _).trans ?_⟩
      unfold triad
      rw [←List.append_assoc,←List.append_assoc]
      exact (List.perm_middle (l₁:=Nightowl.lift (.omitOne 0) A ++ Nightowl.lift (.omitOne 1) B)
        (l₂:=Nightowl.lift (.omitOne 2) C)).symm

theorem order_sum (F G : List (Box (d+1))) (x : Option (Fin 3)) :
    orders (F++G) x=orders F x+orders G x := by
  simp [orders,group,List.filter_append]

theorem order_lift (A : List (Box d)) (s : Side) (x : Option (Fin 3)) :
    orders (Nightowl.lift s A) x=val s x*A.length := by
  induction A with
  | nil => exact (Nat.mul_zero _).symm
  | cons a A ih =>
    refine (next_order (d:=d) (s,a) (Nightowl.lift s A) x).trans ?_
    change val s x+orders (Nightowl.lift s A) x=_
    rw [ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

end Ternary.Crestedhawk
