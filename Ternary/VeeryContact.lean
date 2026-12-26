import Ternary.VeeryGates

/-! Contact identity for an arbitrary subset of bridge directions. -/
namespace Ternary.Veery
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

/-- A single match fixes the moved coordinate, even when many directions
are permitted. No other locations in the donor need to be specified. -/
theorem entry (u : Pick) (r : Point d) (b c : Box d) (h : 0 < matchesAt r c) :
    stripHit u r b c 1 = if u (slot r c) then layer r b c 1 else 0 := by
  induction d with
  | zero => contradiction
  | succ d ih =>
    unfold matchesAt at h
    rw [Root.agreement] at h
    by_cases e : c.1 = .one r.1
    · simp only [stripHit,strip,run,layer,band,slot,e,ite_true,gate_co,head_empty,
        Nat.zero_mul,Nat.zero_add,gate_li]
      have v := at_zero u r.2 b.2 c.2
      unfold stripHit layer at v
      rw [v]; split <;> simp
    · rw [ite_eq_right e] at h
      have z := (absent r.2 b.2 c.2).1 h
      have y := (at_zero u r.2 b.2 c.2).trans z
      have u' := ih r.2 b.2 c.2 h
      unfold stripHit layer at u'
      unfold stripHit at y
      unfold layer at z
      simp only [stripHit,strip,run,layer,band,slot,ite_eq_right e,gate_co,z,y,
        Nat.mul_zero,Nat.add_zero,u']
      split <;> simp

def piece (u : Pick) (r : Point d) (b c : Box d) :=
  if u (slot r c) then edge r b c else 0

theorem piece_eq (u : Pick) (r : Point d) (b c : Box d) :
    piece u r b c = if matchesAt r c = 1 then stripHit u r b c 1 else 0 := by
  by_cases e : matchesAt r c = 1
  · simp [piece,edge,e,entry u r b c (by omega)]
  · simp [piece,edge,e]

end Ternary.Veery
