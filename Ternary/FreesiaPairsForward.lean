import Ternary.DotterelTail

/-! Sum over distinct positions even if some values agree. -/
namespace Ternary.FreesiaPairs
open Cycle Lift
set_option maxHeartbeats 17150000
set_option maxRecDepth 17156

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
/-- The first index is strictly smaller than the second. -/
def forward (g : α → α → Nat) : List α → Nat
  | [] => 0
  | i::t => total t (g i) + forward g t

theorem no_pairs (g : α → α → Nat) (f : α → β) (x : List α)
    (hits : ∀ a ∈ x, ∀ b ∈ x, f a=f b → 0<g a b)
    (z : forward g x=0) : (x.map f).Nodup := by
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [forward] at z
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro h
      obtain ⟨b,hb,e⟩ := List.mem_map.mp h
      have t := hits a (by simp) b (by simp [hb]) e.symm
      have l := total_at (g a) hb
      omega
    · exact ih (fun i hi j hj => hits i (List.mem_cons_of_mem a hi)
        j (List.mem_cons_of_mem a hj)) (by omega)

end Ternary.FreesiaPairs
