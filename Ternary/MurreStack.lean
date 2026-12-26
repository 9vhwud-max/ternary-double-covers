import Ternary.MurrePlace

/-! Singleton tails isolate completions; no extra occurrences survive stripping. -/
namespace Ternary.Murre
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Lapwing
open scoped Classical
variable {d k m : Nat} {α : Type}

def stack (A : List (Box k)) (p : Point d) :=
  A.map fun z => glue z (site p)

theorem stack_load (A : List (Box k)) (p : Point d) (x : Point k) (y : Point d) :
    tally (stack A p) (glue x y) = pin p y * tally A x := by
  induction A with
  | nil => simp [stack,tally]
  | cons z A ih =>
    change tally (glue z (site p) :: stack A p) (glue x y) = _
    rw [tally_head,hit_glue,ih,tally_head,Nat.mul_add,Nat.mul_comm (hit z x)]
    rfl

theorem stack_strip (A : List (Box k)) (p : Point d) (h : Dims A) :
    strip d k (stack A p) = [] := by
  induction A with
  | nil => rfl
  | cons z A ih =>
    change strip d k (glue z (site p) :: stack A p) = []
    rw [strip_bad _ (h z List.mem_cons_self).1]
    exact ih (fun b m => h b (List.mem_cons_of_mem z m))

def repairs (P : List (Point d)) (F : Point d → List (Box k)) :=
  P.flatMap fun y => stack (F y) y

theorem no_trace (P : List (Point d)) (F : Point d → List (Box k)) (h : ∀ p, Dims (F p)) :
    strip d k (repairs P F) = [] := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    change strip d k (stack (F p) p ++ repairs P F) = []
    rw [strip_join,stack_strip _ _ (h p),ih]
    rfl

theorem repair_load (P : List (Point d)) (F : Point d → List (Box k))
    (x : Point k) (y : Point d) :
    tally (repairs P F) (glue x y) = total P (fun p => pin p y * tally (F p) x) := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    change tally (stack (F p) p ++ repairs P F) _ = _
    rw [join_tally,stack_load,ih,total_cons]

theorem correct (F : Point d → List (Box k)) (x : Point k) (y : Point d) :
    tally (repairs (grid d) F) (glue x y) = tally (F y) x :=
  (repair_load _ _ _ _).trans (one_place (fun p => tally (F p) x) y)

end Ternary.Murre
