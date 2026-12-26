import Ternary.PloverWeights

/-! A reversible product of binary steps on one marked box. -/
namespace Ternary.Plover
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

def spin (a : Nat) (b : Box d) (i : Fin d) (f : Weight d) : Weight d :=
  fun v => a*f v + f (flip b v i)

def shake (a : Nat) (b : Box d) : List (Fin d) → Weight d → Weight d
  | [], f => f
  | i::l, f => spin a b i (shake a b l f)

def echo (a : Nat) (b : Box d) (J : List (Fin d)) (f : Weight d) :=
  shake a b J (shake a b J f)

def pulse (a : Nat) (b : Box d) (i : Fin d) (f : Weight d) : Weight d :=
  fun v => fixedMass a*f v + 2*a*f (flip b v i)

variable (a : Nat) (b : Box d) (J : List (Fin d))

theorem shake_add (f g : Weight d) :
    shake a b J (fun v => f v+g v) = fun v => shake a b J f v + shake a b J g v := by
  induction J with
  | nil => rfl
  | cons i l ih => funext v; simp only [shake,ih,spin]; grind

theorem shake_mul (n : Nat) (f : Weight d) :
    shake a b J (fun v => n*f v) = fun v => n*shake a b J f v := by
  induction J with
  | nil => rfl
  | cons i l ih => funext v; simp only [shake,ih,spin]; grind

theorem shake_total (L : List (Box d)) (f : Box d → Weight d) :
    shake a b J (fun v => total L (fun x => f x v)) =
      fun v => total L (fun x => shake a b J (f x) v) := by
  induction L with
  | nil =>
    induction J with
    | nil => rfl
    | cons i l ih => rw [shake,ih]; funext v; simp [spin]
  | cons u l ih => simp only [total_cons,shake_add,ih]

theorem shake_spin (i : Fin d) (f : Weight d) :
    shake a b J (spin a b i f) = spin a b i (shake a b J f) := by
  induction J with
  | nil => rfl
  | cons j l ih =>
    funext v
    simp only [shake,ih,spin]
    rw [flip_comm b v j i]
    grind

theorem echo_step (i : Fin d) (f : Weight d) :
    echo a b (i::J) f = pulse a b i (echo a b J f) := by
  funext v
  simp only [echo,shake,shake_spin,spin,pulse,fixedMass,flip_back]
  grind

theorem echo_scale (n : Nat) (f : Weight d) :
    echo a b J (fun v => n*f v) = fun v => n*echo a b J f v := by
  simp only [echo,shake_mul]

theorem echo_total (L : List (Box d)) (f : Box d → Weight d) :
    echo a b J (fun v => total L (fun x => f x v)) =
      fun v => total L (fun x => echo a b J (f x) v) := by
  simp only [echo,shake_total]

theorem shake_const (n : Nat) : shake a b J (fun _ => n) = fun _ => (a+1)^J.length*n := by
  induction J with
  | nil => simp [shake]
  | cons i l ih => funext v; simp only [shake,spin,ih,List.length_cons,Nat.pow_succ]; grind

end Ternary.Plover
