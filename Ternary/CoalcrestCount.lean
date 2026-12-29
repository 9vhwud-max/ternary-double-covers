import Ternary.CoalcrestGrid

/-! Enumerating windows once each, compatibly with census. -/
namespace Ternary.Coalcrest
open Lower Chart
set_option maxHeartbeats 3750000
set_option maxRecDepth 4096

open scoped Classical
open Torrentduck Shortwing
variable {d : Nat} {x : Window d} {s : Cut} {q : Window d}
theorem layer_nodup (u : Cut) (V : List (Window d)) (n : V.Nodup) : (layer u V).Nodup := by
  exact List.Pairwise.map _ (fun a b h e => h (congrArg Prod.snd e)) n

theorem grid_nodup (d : Nat) : (grid d).Nodup := by
  induction d with
  | zero => exact List.nodup_cons.mpr ⟨(fun h => nomatch h),List.nodup_nil⟩
  | succ d ih =>
    rw [grid]
    simp only [List.nodup_append,layer_nodup _ _ ih,true_and,List.mem_append]
    have h (v : Cut) (x : Window (d+1)) (t : x ∈ layer v (grid d)) : x.1=v :=
      ((layer_mem v x.1 x.2 _).mp t).1.symm
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro a x b y e
      have := h _ _ x
      have := h _ _ y
      grind
    · intro a x b y e
      have := h _ _ x
      rcases y with y|y <;> have := h _ _ y <;> grind
    intro a x b y e
    have := h _ _ x
    rcases y with y|y|y <;> have := h _ _ y <;> grind

theorem total_grid (f : Window d → Nat) : total (grid d) f=census 1 1 f := by
  induction d with
  | zero => exact Nat.add_zero _
  | succ d ih =>
    rw [census]
    simp only [Nat.one_mul,census_add]
    simp only [← ih,total,grid,List.map_append,layer_map,List.sum_append,Nat.add_assoc]

end Ternary.Coalcrest
