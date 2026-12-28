import Ternary.BluebillBinary

/-! The transverse part of both ticket totals is covered by a single panel. -/
namespace Ternary.Bluebill
open Lower Chart
set_option maxHeartbeats 2920000
set_option maxRecDepth 4096

open Poliolimnas Greylag
def rent (o p d k j : Nat) :=
  3*(start o k+start p j)+(12-d)*(slope o k+slope p j)

def Lease (o p f d : Nat) :=
  f≤2 ∧ ∀ k j, k+j≤9 → rent o p d k j≤minimum f (9-(k+j))

theorem uniform : Lease 3 3 2 1 := by
  have h : ∀ k j : Fin 10, k.val+j.val≤9 →
      rent 3 3 1 k.val j.val≤minimum 2 (9-(k.val+j.val)) := by decide
  exact ⟨by decide,fun k j a => h ⟨k,by omega⟩ ⟨j,by omega⟩ a⟩

theorem hot_pair : Lease 0 0 1 1 := by
  have h : ∀ k j : Fin 10, k.val+j.val≤9 →
      rent 0 0 1 k.val j.val≤minimum 1 (9-(k.val+j.val)) := by decide
  exact ⟨by decide,fun k j a => h ⟨k,by omega⟩ ⟨j,by omega⟩ a⟩

theorem cold_pair : Lease 2 1 0 0 := by
  have h : ∀ k j : Fin 10, k.val+j.val≤9 →
      rent 2 1 0 k.val j.val≤minimum 0 (9-(k.val+j.val)) := by decide
  exact ⟨by decide,fun k j a => h ⟨k,by omega⟩ ⟨j,by omega⟩ a⟩

theorem panel_price {o p f d k j : Nat} (b : Lease o p f d)
    (q : Mat) (v : ∀ i h, q i h≤1) (a : k+j+sq q=9) :
    rent o p d k j≤both f q := by
  have t := b.2 k j (by omega)
  rw [show 9-(k+j)=sq q by omega] at t
  exact Nat.le_trans t (floor_panel b.1 q v)

end Ternary.Bluebill
