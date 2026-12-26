import Ternary.VeeryAxes

/-! Tensor probes with selected directions. -/
namespace Ternary.Veery
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

def gate (p : Bool) (x : Fin 3) (s : Side) : Entry :=
  ((localBand x s).1,fun y => if p then (localBand x s).2 y else 0)

def strip (u : Pick) : {d : Nat} → Point d → Box d → Form d
  | 0,_,_ => ()
  | n+1,r,b => (gate (u n) r.1 b.1,strip u r.2 b.2)

def stripHit (u : Pick) (r : Point d) (b c : Box d) (j : Nat) :=
  run (strip u r b) c j

theorem gate_co (p : Bool) (x : Fin 3) (s t : Side) :
    co (gate p x s) t = co (localBand x s) t := rfl

theorem gate_cc (p : Bool) (x : Fin 3) (s : Side) :
    cc (gate p x s) = cc (localBand x s) := rfl

theorem gate_li (p : Bool) (x : Fin 3) (s t : Side) :
    li (gate p x s) t = if p then li (localBand x s) t else 0 := by
  cases p <;> simp [li,gate,eval3]

theorem gate_ll (p : Bool) (x : Fin 3) (s : Side) :
    ll (gate p x s) = if p then ll (localBand x s) else 0 := by
  cases p <;> simp [ll,gate,eval3]

theorem gate_good (p : Bool) (x : Fin 3) (s t : Side) (e : t ≠ .one x) :
    li (gate p x s) t = 0 ∨ li (gate p x s) t = co (gate p x s) t := by
  rw [gate_li,gate_co]
  split
  · exact head_good _ _ _ e
  · exact Or.inl rfl

theorem at_zero (u : Pick) (r : Point d) (b c : Box d) :
    stripHit u r b c 0 = layer r b c 0 := by
  unfold stripHit layer
  induction d with
  | zero => rfl
  | succ d ih => simp only [strip,run,band,gate_co,ih]

theorem diagonal (u : Pick) (r : Point d) (b : Box d) :
    stripHit u r b b 1 = 0 ∧ stripHit u r b b 2 = 0 := by
  unfold stripHit
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    obtain ⟨v,w⟩ := ih r.2 b.2
    simp [strip,run,gate_li,(self_coeff r.1 b.1).2,v,w]

end Ternary.Veery
