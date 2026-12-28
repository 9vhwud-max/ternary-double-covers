import Ternary.RavenBlock

/-! Count ordered off-diagonal pairs of slots. -/
namespace Ternary.Raven
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}

def off (u : Fin d → Nat) (i j : Fin d) := if j=i then 0 else u i*u j

theorem row (u : Fin d → Nat) (h : ∀ i, u i≤1) (i) :
    sumI (off u i)+u i=u i*sumI u := by
  have e : (fun j => off u i j+u i*(if j=i then 1 else 0))=(fun j => u i*u j) := by
    funext j
    by_cases b : j=i
    · have := h i
      rcases show u i=0 ∨ u i=1 by omega with k|k <;> simp [off,b,k]
    simp [off,b]
  have q := congrArg sumI e
  rw [sumI_add,sumI_mul,sumI_delta,Nat.mul_one,sumI_mul] at q
  exact q

def square (u : Fin d → Nat) := sumI (fun i => sumI (off u i))

theorem sq (u : Fin d → Nat) (h : ∀ i, u i≤1) :
    square u+sumI u=sumI u*sumI u := by
  unfold square
  rw [←sumI_add]
  have e : (fun i => sumI (off u i)+u i)=fun i => sumI u*u i :=
    funext (fun i => (row u h i).trans (Nat.mul_comm _ _))
  rw [e,sumI_mul]

def slots (a : Box d) (i : Fin d) := isPair (axis a i)

def coincide (a b : Box d) (i : Fin d) :=
  if axis a i=axis b i then slots a i else 0

theorem slots_le (a : Box d) (i) : slots a i≤1 := by
  unfold slots;cases axis a i <;> simp [isPair]

theorem coincide_le (a b : Box d) (i) : coincide a b i ≤ slots a i := by
  unfold coincide;split <;> omega

theorem slot_sq (a : Box d) : square (slots a)+pairs a=pairs a*pairs a := by
  have k := sq (slots a) (slots_le a)
  have y : sumI (slots a)=pairs a := sumI_pairs a
  rwa [y] at k

end Ternary.Raven
