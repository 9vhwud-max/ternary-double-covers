import Ternary.TraceRingBinary

/-! A finite enumeration of the whole ternary cube. -/
namespace Ternary.TraceRing
open Cycle Lift
set_option maxHeartbeats 10380000
set_option maxRecDepth 10386

open TraceLine (Pt Hit Even here there)
open TraceList (Null Total Free Linear)
variable {n : Nat} {x y : Pt n} {a b : Fin 3} {t : Fin n}
variable {B D : List (Pt n)} {F : Pt n → Bool}
open TraceShell (grow grid cube)
theorem full (x : Pt n) : x∈cube n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (base x)
  | succ n ih =>
    rw [cube,List.mem_append,List.mem_append]
    have h := ih (fun i : Fin n => x i.succ)
    have v := TraceShell.parts x
    rcases (show ∀ a : Fin 3, a=0 ∨ a=1 ∨ a=2 by decide) (x 0) with e|e|e <;>
      rw [e] at v
    · exact Or.inl (Or.inl (List.mem_map.mpr ⟨_,h,v⟩))
    · exact Or.inl (Or.inr (List.mem_map.mpr ⟨_,h,v⟩))
    exact Or.inr (List.mem_map.mpr ⟨_,h,v⟩)

theorem size (n : Nat) : (cube n).length=3^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cube,List.length_append,List.length_map,ih,Nat.pow_succ]
    omega

end Ternary.TraceRing
