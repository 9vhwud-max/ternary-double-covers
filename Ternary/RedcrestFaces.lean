import Ternary.RedcrestScreen

/-! The restricted list recovers both noncentral rows. -/
namespace Ternary.Redcrest
open Lower Chart
set_option maxHeartbeats 5900000
set_option maxRecDepth 5906

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
variable {x y a t : Ink}
open Moorhen
open Olivewing
open Bluehood

theorem arrival (p : Fan L v z i j k a) (t u : Ink) :
    child (square v i j a t) k u = tile z i j k a t u := by
  obtain ⟨_,w,_,_,rfl⟩ := p.left.step
  unfold Moorhen.square tile child
  rw [put_comm _ i k _ _ p.left.ik,put_comm _ j k _ _ p.right.ik,put_twice]

theorem screen_cover (h : Double L) (p : Fan L v z i j k a)
    (hi : Clean L [i,k,l] z l) (hj : Clean L [j,k,l] z l)
    (t u : Ink) (nu : axis z k≠some u) :
    2 ≤ countAt (screen L z j k l) (tile z i j k a t u) := by
  rw [←p.opened t]
  apply screen_shift
  intro b hb
  obtain ⟨x,hx⟩ := letter (tick_live p.left.end_tick)
  have m := common_omission h p hb hx
  have sk := home_pair h p hb
  have sj := (both_sides p hb).2
  have sl := outer_pair h p hb hi hj
  refine ⟨⟨?_,.inl (by rw [m,hx])⟩,?_⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl <;> assumption
  rw [←arrival p]
  exact carry_letter hb sk (by rw [m]; intro e; exact nu (by rw [e] at hx; exact hx))

theorem screen_face (h : Double L) (p : Fan L v z i j k a) (q : i≠l) (r : j≠l) (s : k≠l)
    (hi : Clean L [i,k,l] z l) (hj : Clean L [j,k,l] z l)
    (t u : Ink) (hk : axis z k=some x)
    (cap : ∀ w, shares [i,j,k,l] z w → countAt L w ≤ 2) :
    Exposed (screen L z j k l) [j,k,l] (tile z i j k a t u) (if u=x then 0 else 2) := by
  refine ⟨?_,fun _ hb => (checked hb).1⟩
  by_cases e : u=x
  · rw [ite_eq_left e]
    apply screen_blank
    · rw [(read_tile p.ij p.left.ik p.right.ik z a t u).2.2,hk,e]
    exact inside z i j k a t u l (by simp; grind)
  rw [ite_eq_right e]
  apply Nat.le_antisymm
  · apply Nat.le_trans (screen_cap ..)
    exact cap _ ((inside z i j k a t u).restrict (by intro n hn; simp at hn ⊢; grind))
  exact screen_cover h p hi hj t u (by simp [hk,Ne.symm e])

end Ternary.Redcrest
