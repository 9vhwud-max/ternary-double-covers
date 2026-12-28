import Ternary.RailbirdScale

/-! Two consecutive coordinate blocks for points, windows and boxes. -/
namespace Ternary.Railbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear

variable {α : Type} {k : Nat}

def stack {α : Type} {k : Nat} :
    {d : Nat} → Word α d → Word α k → Word α (k+d)
  | 0, _, y => y
  | _+1, x, y => (x.1, stack x.2 y)

theorem blocks (w : Word α (k+d)) :
    ∃ x : Word α d, ∃ y : Word α k, w=stack x y := by
  induction d with
  | zero => exact ⟨(),w,rfl⟩
  | succ d ih =>
    obtain ⟨v,w⟩ := w
    obtain ⟨x,y,rfl⟩ := ih w
    exact ⟨(v,x),y,rfl⟩

theorem after_value (f : Signal d) (x : Window d) (y : Window k) :
    late k f (stack x y)=f x := by
  induction d with
  | zero => cases x;rfl
  | succ d ih =>
    obtain ⟨v,x⟩ := x
    exact ih (cut f v) x

theorem before_value (f : Signal d) (x : Window d) (y : Window k) :
    early f k (stack y x)=f x := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih y.2

theorem hits_product (a : Box d) (b : Box k) (x : Point d) (y : Point k) :
    hit (stack a b) (stack x y)=hit a x*hit b y := by
  induction d with
  | zero => exact (Nat.one_mul _).symm
  | succ d ih =>
    change a.1.hit x.1 * hit (stack a.2 b) (stack x.2 y)=a.1.hit x.1*hit a.2 x.2*hit b y
    rw [ih,Nat.mul_assoc]

theorem vol_product (a : Box d) (b : Box k) (x : Window d) (y : Window k) :
    vol (stack x y) (stack a b)=vol x a*vol y b := by
  induction d with
  | zero => exact (Nat.one_mul _).symm
  | succ d ih =>
    change overlap x.1 a.1 * vol (stack x.2 y) (stack a.2 b)=
      overlap x.1 a.1 * vol x.2 a.2 * vol y b
    rw [ih,Nat.mul_assoc]

end Ternary.Railbird
