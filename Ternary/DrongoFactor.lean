import Ternary.DrongoBlock

/-! The exclusive-or of the low signals factors over the Cartesian product. -/
namespace Ternary.Drongo
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow

variable {k : Nat}

def times (U : List (List (Box d))) (V : List (List (Box k))) :=
  U.flatMap (fun C => V.map (product C))

theorem product_low (A : List (Box d)) (B : List (Box k)) (x : Window d) (y : Window k) :
    firstBit (product A B) (stack x y)=firstBit A x * firstBit B y := by
  change total (product A B) (vol (stack x y))%2=_*_
  rw [trace_product,Nat.mul_mod]
  change (firstBit A x*firstBit B y)%2=_
  exact Nat.mod_eq_of_lt (by have := Nat.mul_le_mul (digit A x) (digit B y);omega)

theorem distribute {α β γ : Type} (U : List α) (V : List β) (a : α → β → γ)
    (f : α → Nat) (g : β → Nat) (r : γ → Nat)
    (h : ∀ i j, r (a i j)=f i*g j) :
    total (U.flatMap fun i => V.map (a i)) r=total U f*total V g := by
  induction U with
  | nil => simp [total]
  | cons i U ih =>
    have x : total (V.map (a i)) r=f i*total V g := by
      rw [←total_scale];simp [total,Function.comp_def,h]
    rw [total_cons,Nat.add_mul,←ih,←x,List.flatMap_cons]
    simp [total]

theorem product_joint (U : List (List (Box d))) (V : List (List (Box k)))
    (x : Window d) (y : Window k) :
    together (times U V) firstBit (stack x y) =
      (together U firstBit x*together V firstBit y)%2 := by
  unfold together times
  rw [distribute U V product (fun A => firstBit A x) (fun B => firstBit B y)
      _ (fun A B => product_low A B x y),Nat.mul_mod]

end Ternary.Drongo
