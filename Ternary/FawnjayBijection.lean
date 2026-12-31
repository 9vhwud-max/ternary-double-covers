import Ternary.SkyjayConservation

/-! All four alternative pairs force unique partners. -/
namespace Ternary.Fawnjay
open Cycle Lift
set_option maxHeartbeats 7100000
set_option maxRecDepth 7106

open Rustywing (Hue)
open Marshjay
variable {d : Nat}
open Larkjay
open Fernjay
open Rainjay
open Reedjay
variable {k : Nat}
open Juniperjay
open Skyjay

theorem exhausted (t a b c l u : Slot)
    (pa : a≠t) (pb : b≠t) (pc : c≠t) (pl : l≠t)
    (ab : a≠b) (ac : a≠c) (al : a≠l) (bc : b≠c) (bl : b≠l) (cl : c≠l)
    (m : u≠t) : u=a ∨ u=b ∨ u=c ∨ u=l := by
  apply Classical.byContradiction
  intro e
  have h : [t,a,b,c,l,u].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind
  have w : [t,a,b,c,l,u] ⊆ List.finRange 5 := fun _ _ => List.mem_finRange _
  have v := h.length_le_of_subset w
  rw [List.length_finRange] at v
  exact (by decide : ¬6≤5) v

/-- A surjection from the other four slots onto a binary square uses no duplicate. -/
theorem unique_pair (X Y : Slot → Hue) (t : Slot)
    (f : ∀ a b, a≠X t → b≠Y t → ∃ u, X u=a ∧ Y u=b)
    {u v : Slot} (p : u≠t) (q : v≠t) (r : X u=X v) (s : Y u=Y v) : u=v := by
  let a := alt (X t) false
  let b := alt (X t) true
  let c := alt (Y t) false
  let l := alt (Y t) true
  have A : a≠X t := away _ _
  have B : b≠X t := away _ _
  have C : c≠Y t := away _ _
  have D : l≠Y t := away _ _
  have e : a≠b := fun h => Bool.false_ne_true (alt_inj _ _ _ h)
  have g : c≠l := fun h => Bool.false_ne_true (alt_inj _ _ _ h)
  obtain ⟨w,wm,wn⟩ := f a c A C
  obtain ⟨x,xm,xn⟩ := f a l A D
  obtain ⟨y,ym,yn⟩ := f b c B C
  obtain ⟨z,zm,zn⟩ := f b l B D
  have h (k : Slot) (m : k≠t) : k=w ∨ k=x ∨ k=y ∨ k=z := by
    apply exhausted t _ _ _ _ k <;> grind
  have i := h u p
  have j := h v q
  grind

end Ternary.Fawnjay
