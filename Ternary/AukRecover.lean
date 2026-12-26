import Ternary.AukShade

/-! Recovery of the omission counts from observed incidences. -/
namespace Ternary.Auk
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine


variable {α : Type} {l : List α} {p : Map2} {w : α → Nat} {u v : α → Ink}

theorem horizontals (hp : ∀ a b, 2*p a b=pairs2 l w u v a b) (a : Ink) :
    horiz p a = shade l w u a := by
  have he := sum_row l w u v a
  rw [show pairs2 l w u v a = (fun b => 2*p a b) from funext (fun b => (hp a b).symm)] at he
  unfold horiz
  simp only [sum3] at he ⊢
  omega

theorem verticals (hp : ∀ a b, 2*p a b=pairs2 l w u v a b) (b : Ink) :
    vert p b = shade l w v b :=
  horizontals (p:=fun y x => p x y)
    (fun y x => (hp x y).trans (pairs2_comm l w u v x y)) b

theorem recover (hp : ∀ a b, 2*p a b=pairs2 l w u v a b) :
    area p = 2*total l w := by
  rw [area,funext (horizontals hp)]
  exact shade_sum l w u

theorem miss_count (hp : ∀ a b, 2*p a b=pairs2 l w u v a b) (a b : Ink) :
    miss p a b = omitted l w u v a b := by
  have et := overlap2 l w u v a b
  rw [←horizontals hp,←verticals hp,←hp] at et
  have em := recover hp
  unfold miss mass2
  omega

theorem to_plane (hb : ∀ a b, p a b≤1)
    (hp : ∀ a b, 2*p a b=pairs2 l w u v a b) : Plane p := by
  have em := recover hp
  refine ⟨hb,?_,?_,?_,?_⟩
  · intro a b
    rw [hp,horizontals hp]
    exact pairs2_le l w u v a b
  · intro a b
    rw [hp,verticals hp,pairs2_comm]
    exact pairs2_le l w v u b a
  · unfold mass2; omega
  · intro a b
    rw [miss_count hp,horizontals hp,verticals hp,hp,overlap2]
    unfold mass2; omega

end Ternary.Auk
