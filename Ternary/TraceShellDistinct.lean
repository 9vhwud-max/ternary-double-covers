import Ternary.TraceShellGrow

/-! No repetition in the binary seed. -/
namespace Ternary.TraceShell
open Cycle Lift
set_option maxHeartbeats 10370000
set_option maxRecDepth 10376

open TraceLine (Pt Hit Even here there)
open TraceList (Null Total Free Linear)
variable {n : Nat} {x y : Pt n} {a b : Fin 3} {t : Fin n}
variable {B D : List (Pt n)} {F : Pt n → Bool}
theorem keeps (a : Fin 3) (h : B.Nodup) : (B.map (grow a)).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ h
  intro x y p e
  apply p
  funext i
  simpa only [tail] using congrFun e i.succ

theorem distinct (n : Nat) : (grid n).Nodup := by
  induction n with
  | zero => simp [grid]
  | succ n ih =>
    rw [grid,List.nodup_append]
    refine ⟨keeps 0 ih,keeps 1 ih,?_⟩
    intro x p y q e
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp p
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp q
    exact (by decide : (0 : Fin 3)≠1) (congrFun e 0)

end Ternary.TraceShell
