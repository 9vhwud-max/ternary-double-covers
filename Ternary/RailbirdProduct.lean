import Ternary.RailbirdStack

/-! Multiplicativity for actual lists of product occurrences. -/
namespace Ternary.Railbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear

variable {k : Nat}

def product (A : List (Box d)) (B : List (Box k)) : List (Box (k+d)) :=
  A.flatMap fun a => B.map (stack a)

theorem length_product (A : List (Box d)) (B : List (Box k)) :
    (product A B).length=A.length*B.length := by
  induction A with
  | nil => simp [product]
  | cons a A ih =>
    unfold product at *
    simp [ih,Nat.add_mul,Nat.add_comm]

theorem total_product (A : List (Box d)) (B : List (Box k))
    (f : Box d → Nat) (g : Box k → Nat) (h : Box (k+d) → Nat)
    (p : ∀ a b, h (stack a b)=f a*g b) :
    total (product A B) h=total A f*total B g := by
  induction A with
  | nil => simp [product,total]
  | cons a A ih =>
    have x : total (B.map (stack a)) h=f a*total B g := by
      rw [←total_scale];simp [total,Function.comp_def,p]
    rw [total_cons,Nat.add_mul,←ih,←x]
    change total (B.map (stack a) ++ product A B) h=_
    simp [total]

theorem point_product (A : List (Box d)) (B : List (Box k)) (x : Point d) (y : Point k) :
    tally (product A B) (stack x y)=tally A x*tally B y :=
  total_product A B (fun b => hit b x) (fun b => hit b y)
    (fun b => hit b (stack x y)) (fun a b => hits_product a b x y)

theorem trace_product (A : List (Box d)) (B : List (Box k)) (x : Window d) (y : Window k) :
    total (product A B) (vol (stack x y))=total A (vol x)*total B (vol y) :=
  total_product A B (vol x) (vol y) (vol (stack x y)) (fun a b => vol_product a b x y)

end Ternary.Railbird
