import Ternary.MurreJoin

/-! A singleton site is counted exactly once by the ternary census. -/
namespace Ternary.Murre
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Lapwing
open scoped Classical
variable {d k m : Nat} {α : Type}

theorem one_place (f : Point d → Nat) (x : Point d) :
    total (grid d) (fun y => pin y x * f y) = f x := by
  induction d with
  | zero =>
    change 1 * f () + 0 = f ()
    simp
  | succ d ih =>
    have e (i : Fin 3) :
        total (grid d) (fun y => pin (d := d+1) (i,y) x * f (i,y)) =
          (Side.one i).hit x.1 * f (i,x.2) := by
      change total (grid d) (fun y => (Side.one i).hit x.1 * pin y x.2 * f (i,y)) = _
      simp only [Nat.mul_assoc]
      rw [total_scale,ih (fun y => f (i,y))]
    have j : total (grid (d+1)) (fun y => pin y x * f y) =
        total ([0,1,2] : List (Fin 3)) (fun i =>
          total (grid d) (fun y => pin (d := d+1) (i,y) x * f (i,y))) :=
      words_step _ (fun y => pin y x * f y)
    rw [j]
    simp only [total_cons,total_nil,e]
    change _ = f (x.1,x.2)
    have t : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 := by omega
    rcases t with t|t|t <;> simp [t,Side.hit]

theorem one_sum (x : Point d) : total (grid d) (fun y => pin y x) = 1 := by
  simpa using one_place (fun _ => 1) x

theorem site_sum (x : Point d) : total (grid d) (pin x) = 1 := by
  have e : pin x = fun y => pin y x := by
    funext y
    by_cases k : y = x
    · subst y; rfl
    · rw [absent x y k,absent y x (Ne.symm k)]
  rw [e,one_sum]

end Ternary.Murre
