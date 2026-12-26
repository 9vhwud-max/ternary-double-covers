import Ternary.PloverBinary

/-! Self-adjointness inside each panel. -/
namespace Ternary.Plover
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

theorem shake_le (a : Nat) {v : Window d} (hj : J ⊆ I) (hv : shares I c v) (hb : vol v b = 1)
    {f g : Weight d} (h : ∀ w, shares I c w → vol w b = 1 → f w ≤ g w) :
    shake a b J f v ≤ shake a b J g v := by
  induction J generalizing v with
  | nil => exact h v hv hb
  | cons i l ih =>
    have ht : i∈I := hj List.mem_cons_self
    have hl : l ⊆ I := fun _ hz => hj (List.mem_cons_of_mem _ hz)
    exact Nat.add_le_add (Nat.mul_le_mul_left a (ih hl hv hb))
      (ih hl (hv.flip_at b ht) (by rw [vol_flip,hb]))

theorem echo_le (a : Nat) {v : Window d} (hj : J ⊆ I) (hv : shares I c v) (hb : vol v b = 1)
    {f g : Weight d} (h : ∀ w, shares I c w → vol w b = 1 → f w ≤ g w) :
    echo a b J f v ≤ echo a b J g v := by
  exact shake_le a hj hv hb (fun _ hw hk => shake_le a hj hw hk h)

variable (a P Q : Nat) (c : Window d) (b : Box d)

theorem spin_swap {i : Fin d} (hi : i∈I) (f g : Weight d) :
    onBox P Q I c b (fun v => f v * spin a b i g v) =
    onBox P Q I c b (fun v => spin a b i f v * g v) := by
  have hf := onBox_flip P Q I c b hi (fun v => f v*g (flip b v i))
  simp only [flip_back] at hf
  have hx (v : Window d) : f v * spin a b i g v = a*(f v*g v)+f v*g (flip b v i) := by
    unfold spin; grind
  have hy (v : Window d) : spin a b i f v*g v = a*(f v*g v)+f (flip b v i)*g v := by
    unfold spin; grind
  simp only [hx,hy,onBox_plus,hf]

theorem shake_swap (hj : J ⊆ I) (f g : Weight d) :
    onBox P Q I c b (fun v => f v*shake a b J g v) =
    onBox P Q I c b (fun v => shake a b J f v*g v) := by
  induction J generalizing f with
  | nil => rfl
  | cons i l ih =>
    have ht : i∈I := hj List.mem_cons_self
    have hl : l ⊆ I := fun _ hz => hj (List.mem_cons_of_mem _ hz)
    rw [shake,spin_swap a P Q c b ht,ih hl,shake_spin,shake]

theorem echo_swap (hj : J ⊆ I) (f g : Weight d) :
    onBox P Q I c b (fun v => f v*echo a b J g v) =
    onBox P Q I c b (fun v => shake a b J f v*shake a b J g v) :=
  shake_swap a P Q c b hj f _

theorem shake_sum (hj : J ⊆ I) (f : Weight d) :
    onBox P Q I c b (shake a b J f) = (a+1)^J.length*onBox P Q I c b f := by
  have h := shake_swap a P Q c b hj (fun _ => 1) f
  simpa only [Nat.one_mul,shake_const,Nat.mul_one,onBox_mul] using h

end Ternary.Plover
