import Ternary.AukRecover

/-! The shared omission constraint for an actual list of words. -/
namespace Ternary.Auk
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine


def pairs3 {α : Type} (l : List α) (u v w : α → Ink) (a b c : Ink) :=
  total l (fun e => allow (u e) a * allow (v e) b * allow (w e) c)

/-- The same list of boxes witnesses all parallel planes at once. -/
theorem to_book {α : Type} {l : List α} {u v w : α → Ink} {F : Map3}
    (hb : ∀ a b c, F a b c ≤ 1) (hp : ∀ a b c, 2*F a b c=pairs3 l u v w a b c) :
    Book F := by
  have hh (c a b : Ink) : 2*pageZ F c a b =
      pairs2 l (fun e => allow (w e) c) u v a b := by
    rw [pageZ,hp]
    unfold pairs2 pairs3; apply congrArg; funext e; simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  refine ⟨?_,?_,?_,?_⟩
  · intro a
    exact to_plane (hb a) (l:=l) (w:=fun e => allow (u e) a) (u:=v) (v:=w) (hp a)
  · intro b
    apply to_plane (fun a c => hb a b c) (l:=l) (w:=fun e => allow (v e) b) (u:=u) (v:=w)
    intro a c
    rw [hp]
    unfold pairs2 pairs3; apply congrArg; funext e; simp [Nat.mul_assoc,Nat.mul_comm]
  · exact fun c => to_plane (fun a b => hb a b c) (hh c)
  · intro a b c
    let g (e : α) := pinAt (u e) a * pinAt (v e) b
    have he (t : Ink) : miss (pageZ F t) a b = shade l g w t := by
      rw [miss_count (hh t)]
      unfold omitted shade g
      apply congrArg; funext e; simp [Nat.mul_assoc,Nat.mul_comm]
    rw [he,funext he,shade_sum]
    exact Nat.mul_le_mul_left 2 (shade_le l g w c)

end Ternary.Auk
