import Ternary.PloverEnergy

/-! A squared estimate using only the light part of the input. -/
namespace Ternary.Plover
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

def lit (L : List (Box d)) (v : Window d) := if countAt L v = 2 then 1 else 0
def distance (J : List (Fin d)) (b e : Box d) := total J (fun i => diff (axis b i) (axis e i))
def spread (L : List (Box d)) (J : List (Fin d)) (v : Window d) := total J (prodAt (units L v))
def profit (a : Nat) (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  lit L v * excess a J.length (spread L J v)

theorem square_gap (x y : Nat) : 2*x*y ≤ x^2+y^2 := by
  rcases Nat.le_total x y with h|h
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h; grind
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h; grind

private theorem local_gap (a : Nat) (L : List (Box d)) (J : List (Fin d))
    (v w : Window d) :
    2*profit a L J v * profit a L J w ≤
       (profit a L J v)^2*lit L w + lit L v*(profit a L J w)^2 := by
  have := square_gap (profit a L J v) (profit a L J w)
  by_cases h : countAt L v=2 <;> by_cases g : countAt L w=2 <;>
    simp [profit,lit,h,g] at this ⊢
  omega

private theorem envelope (a : Nat) (hj : J ⊆ I) {v : Window d} (hv : shares I c v)
    (hb : vol v b=1) (L : List (Box d)) :
    2*(profit a L J v * echo a b J (profit a L J) v) ≤
      (profit a L J v)^2*echo a b J (lit L) v +
        lit L v*echo a b J (fun w => (profit a L J w)^2) v := by
  have hh := echo_le a hj hv hb (fun w _ _ => local_gap a L J v w)
  simp only [echo,shake_add,shake_mul] at hh ⊢
  rwa [Nat.mul_assoc 2] at hh

theorem reflection (P Q a : Nat) (c : Window d) (b : Box d) (hj : J ⊆ I) (L : List (Box d)) :
    onBox P Q I c b (fun v => (shake a b J (profit a L J) v)^2) ≤
    onBox P Q I c b (fun v => lit L v * echo a b J (fun w => (profit a L J w)^2) v) := by
  have hh := onBox_le P Q I c b (fun v hv hb => envelope a hj hv hb L)
  rw [onBox_mul,onBox_plus,echo_swap a P Q c b hj,echo_swap a P Q c b hj,echo_swap a P Q c b hj] at hh
  have hr := echo_swap a P Q c b hj (lit L) (fun v => (profit a L J v)^2)
  have he := show (fun v => shake a b J (fun w => (profit a L J w)^2) v * shake a b J (lit L) v) =
      fun v => shake a b J (lit L) v * shake a b J (fun w => (profit a L J w)^2) v from
    funext (fun _ => Nat.mul_comm _ _)
  rw [he] at hh
  rw [hr]
  simp only [Nat.pow_two] at hh ⊢
  omega

end Ternary.Plover
