import Ternary.VeeryContact

/-! Zeroth through second moments on selected directions. -/
namespace Ternary.Veery
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

/-- Selective contacts use the number of selected bridges for the moments
but keep the original corner volume. -/
theorem counts (h : matchesAt r b = 0) (u : Pick) :
    let k := number (axes r b) u
    let m := 2^(bridges r b)
    let v := strip u r b
    mass v 0 = m ∧ 2 * mass v 1 = k * m ∧ 8 * mass v 2 + k * m = k*k*m := by
  induction d with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ d ih =>
    obtain ⟨e,g⟩ := rest_reg h
    obtain ⟨x,y,z⟩ := ih g
    have p := size_entry r.1 b.1 e
    dsimp only
    by_cases v : b.1 = .omitOne r.1
    · rw [ite_eq_left v] at p
      have s (i : Nat) (A : List Nat) :
          number (i :: A) u = (if u i then 1 else 0) + number A u := by simp [number]
      simp only [axes,bridges,ite_eq_left v,s,strip,Tropicbird.mass,gate_cc,gate_ll,
        p.1,p.2,x,Nat.pow_succ]
      generalize number (axes r.2 b.2) u = k at *
      generalize 2^(bridges r.2 b.2) = m at *
      split <;> grind
    · rw [ite_eq_right v] at p
      simp only [axes,bridges,ite_eq_right v,strip,Tropicbird.mass,gate_cc,gate_ll,p.1,p.2,
        ite_self,Nat.one_mul,Nat.zero_mul,Nat.add_zero]
      exact ⟨x,y,z⟩

theorem totals (q : Twice L) (h : matchesAt r b = 0) (u : Pick) :
    let k := number (axes r b) u
    let m := 2^(bridges r b)
    let v := fun j => weighted L fun c => stripHit u r b c j
    v 0 = 2*m ∧ v 1 = k*m ∧ 4 * v 2 + k*m = k*k*m := by
  obtain ⟨x,y,z⟩ := counts h u
  dsimp only [stripHit]
  rw [count q,count q,count q]
  exact ⟨congrArg (2 * ·) x,y,by rw [← Nat.mul_assoc]; exact z⟩

end Ternary.Veery
