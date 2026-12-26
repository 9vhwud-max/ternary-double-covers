import Ternary.ZosteropsTwin

/-! A section with no heavy point cannot contain either endpoint of the heavy pair. -/
namespace Ternary.Zosterops
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine

open Skua


def quiet (n : Nat) := if n=0 then 1 else 0

def openCount (r : Fin 3 → Nat) := sum3 (fun z => quiet (r z))

def tickets (L : List (Box d)) (J : List (Fin d)) (c : Window d) (i : Fin d) :=
  openCount (mass L J c i)

theorem quiet_two {r : Fin 3 → Nat} (he : 0 < sum3 r) : openCount r ≤ 2 := by
  simp only [openCount,quiet,sum3] at *
  (repeat' split) <;> omega

theorem one_slot (r : Fin 3 → Nat) (z : Fin 3) : r z ≤ sum3 r := by
  unfold sum3
  rcases (show z=0 ∨ z=1 ∨ z=2 by omega) with rfl|rfl|rfl <;> omega

theorem two_slots (r : Fin 3 → Nat) (z w : Fin 3)
    (hz : 1 ≤ r z) (hw : 1 ≤ r w) (hne : w ≠ z) :
    r z + 1 ≤ sum3 r ∧ openCount r ≤ 1 := by
  simp only [openCount,quiet,sum3]
  rcases (show z=0 ∨ z=1 ∨ z=2 by omega) with rfl|rfl|rfl <;>
    rcases (show w=0 ∨ w=1 ∨ w=2 by omega) with rfl|rfl|rfl <;>
    (repeat' split) <;> omega

theorem slot_loss (h : Double L) (hj : J.Nodup) {i : Fin d} (hi : i∈J)
    (x : Row) (ht : storm L (stamp J c x) = 1) :
    mass L J c i (x i.val) + live L (stamp J c x) i ≤ room J (storm L) c ∧
    tickets L J c i + live L (stamp J c x) i ≤ 2 := by
  have hz := mass_contains hj hi L c x (x i.val)
  rw [through hj hi,ht] at hz
  rw [←mass_sum hj hi,tickets]
  by_cases hl : live L (stamp J c x) i = 1
  · obtain ⟨w,hw,he⟩ := twin h hl ht
    rw [read_stamp,ite_eq_left hi] at hw
    have hh := mass_contains hj hi L c x w
    rw [←section_stamp hj hi,stamp_change hi,he] at hh
    have hg := two_slots _ _ _ hz hh (fun e => hw (congrArg some e))
    omega
  have hb := live_bit L (stamp J c x) i
  have he := one_slot (mass L J c i) (x i.val)
  have hx := quiet_two (r:=mass L J c i) (by omega)
  omega

end Ternary.Zosterops
