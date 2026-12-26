import Ternary.FulmarBlock

/-! Factor the exact equation into its two sets of coordinates. -/
namespace Ternary.Fulmar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore
variable {j d : Nat} {L : List (Box j)} {c : Window j}

variable {A : List (Block j d)} {M : List (Box (d+j))}

theorem stack_double (v : Valid A) (x : Point j) (y : Point d) :
    tally (stack A) (merge x y) =
      2*total A (fun a => inner a.1 x * hit a.2 y) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    change tally (Lift.tensor a.1 [a.2] ++ stack A) _ = _
    rw [Cycle.count_join,Lift.count_tensor,split_merge,
      ih (fun u hu => v u (by simp [hu])),total_cons,Nat.mul_add,←Nat.mul_assoc]
    have hx : tally a.1 x = 2*inner a.1 x := by
      have := (v a (by simp)).2.1 x
      unfold inner; omega
    have hy : tally [a.2] y = hit a.2 y := by simp [tally]
    rw [hx,hy]

theorem cover_eq (v : Valid A) (h : DawnMix.Mixed (stack A) M)
    (x : Point j) (y : Point d) :
    total A (fun a => inner a.1 x * hit a.2 y) +
      total M (fun b => hit (separate d j b).1 x * hit (separate d j b).2 y) = 1 := by
  have hx := h (merge x y)
  rw [stack_double v] at hx
  have hm : tally M (merge x y) =
      total M (fun b => hit (separate d j b).1 x * hit (separate d j b).2 y) := by
    unfold tally total
    simp only [hit_merge]
  rw [hm] at hx
  omega

theorem mass_total_aux {α : Type} (C : List α) (c : Window j)
    (f : Point j → α → Nat) :
    mass c (fun x => total C (f x)) = total C (fun b => mass c (fun x => f x b)) := by
  induction C with
  | nil =>
    simp only [total_nil]
    simpa using mass_mul c 0 (fun _ => 1)
  | cons a C ih => simp only [total_cons,mass_add,ih]

theorem mass_product {α : Type} (C : List α) (c : Window j) (w : Window d)
    (f : α → Point j → Nat) (t : α → Box d) :
    mass c (fun x => mass w (fun y => total C (fun u => f u x * hit (t u) y))) =
    total C (fun u => vol w (t u)*mass c (f u)) := by
  have swap (x : Point j) :
      mass w (fun y => total C (fun u => f u x * hit (t u) y)) =
        total C (fun u => vol w (t u)*f u x) := by
    rw [mass_total_aux C w (fun y u => f u x * hit (t u) y)]
    simp only [mass_mul,mass_hit,Nat.mul_comm]
  simp only [swap]
  rw [mass_total_aux C c (fun x u => vol w (t u)*f u x)]
  simp only [mass_mul]

end Ternary.Fulmar
