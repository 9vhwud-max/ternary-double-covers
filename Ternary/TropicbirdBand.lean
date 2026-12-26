import Ternary.TropicbirdTransport

/-! The first two layers outside a non-root binary subcube. -/
namespace Ternary.Tropicbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

/-- Bridges are the two-letter sides which miss the root. -/
def bridges : {d : Nat} → Point d → Box d → Nat
  | 0,_,_ => 0
  | _+1,r,b => if b.1 = .omitOne r.1 then bridges r.2 b.2 + 1 else bridges r.2 b.2

abbrev matchesAt (r : Point d) (c : Box d) := Root.agreement r c

theorem bridges_le (r : Point d) (b : Box d) : bridges r b ≤ d := by
  induction d with
  | zero => exact Nat.le_refl 0
  | succ d ih =>
    have e := ih r.2 b.2
    rw [bridges]; split <;> omega

theorem rest_reg {r : Point (d+1)} {b : Box (d+1)} (h : matchesAt r b = 0) :
    b.1 ≠ .one r.1 ∧ matchesAt r.2 b.2 = 0 := by
  simp only [matchesAt,Root.agreement] at h
  split at h
  · omega
  · exact ⟨by assumption,h⟩

/-- The constant coefficient samples the real non-root corner of a box;
the linear coefficient permits one move to the root on a bridge. -/
def localBand (x : Fin 3) (s : Side) : Entry :=
  (fun y => if y=x then 0 else s.hit y,
   fun y => if y=x ∧ s = .omitOne x then 1 else 0)

def band : {d : Nat} → Point d → Box d → Form d
  | 0,_,_ => ()
  | _+1,r,b => (localBand r.1 b.1,band r.2 b.2)

theorem self_coeff (x : Fin 3) (s : Side) :
    co (localBand x s) s = cc (localBand x s) ∧ li (localBand x s) s = 0 := by
  cases s <;> rename_i y <;> revert y x <;> decide

theorem size_entry (x : Fin 3) (s : Side) (e : s ≠ .one x) :
    if s = .omitOne x then cc (localBand x s) = 2 ∧ ll (localBand x s) = 1
    else cc (localBand x s) = 1 ∧ ll (localBand x s) = 0 := by
  cases s <;> rename_i y <;> revert e <;> revert y x <;> decide

theorem head_good (x : Fin 3) (s t : Side) (e : t ≠ .one x) :
    li (localBand x s) t = 0 ∨ li (localBand x s) t = co (localBand x s) t := by
  cases s <;> cases t <;> rename_i y z <;> revert e <;> revert y z x <;> decide

theorem head_empty (x : Fin 3) (s : Side) : co (localBand x s) (.one x) = 0 := by
  cases s <;> rename_i y <;> revert y x <;> decide

def layer (r : Point d) (b c : Box d) (j : Nat) := run (band r b) c j

theorem own (r : Point d) (b : Box d) :
    layer r b b 0 = mass (band r b) 0 ∧ layer r b b 1 = 0 ∧ layer r b b 2 = 0 := by
  unfold layer
  induction d with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ d ih =>
    obtain ⟨u,v,w⟩ := ih r.2 b.2
    obtain ⟨k,l⟩ := self_coeff r.1 b.1
    simp [band,run,mass,k,l,u,v,w]

end Ternary.Tropicbird
