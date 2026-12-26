import Ternary.TropicbirdBand

/-! Three denominator-free moment identities. -/
namespace Ternary.Tropicbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

/-- Denominator-free first and second factorial moments. -/
theorem sizes (h : matchesAt r b = 0) :
    let k := bridges r b
    let v := band r b
    mass v 0 = 2^k ∧
      2 * mass v 1 = k * 2^k ∧
      8 * mass v 2 + k * 2^k = k*k * 2^k := by
  induction d with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ d ih =>
    obtain ⟨e,g⟩ := rest_reg h
    obtain ⟨x,y,z⟩ := ih g
    have p := size_entry r.1 b.1 e
    dsimp only
    by_cases u : b.1 = .omitOne r.1
    · rw [ite_eq_left u] at p
      simp only [bridges,ite_eq_left u,band,mass,p.1,p.2,x,Nat.pow_succ]
      generalize bridges r.2 b.2 = k at *
      generalize 2^k = m at *
      grind
    · rw [ite_eq_right u] at p
      simp only [bridges,ite_eq_right u,band,mass,p.1,p.2,Nat.one_mul,Nat.zero_mul,
        Nat.add_zero]
      exact ⟨x,y,z⟩

theorem ledger (q : Twice L) (h : matchesAt r b = 0) :
    let k := bridges r b
    let v := fun j => weighted L fun c => layer r b c j
    v 0 = 2*2^k ∧ v 1 = k * 2^k ∧ 4 * v 2 + k * 2^k = k*k * 2^k := by
  obtain ⟨x,y,z⟩ := sizes h
  dsimp only [layer]
  rw [count q,count q,count q]
  exact ⟨congrArg (2 * ·) x,y,by rw [← Nat.mul_assoc];exact z⟩

theorem mass_self (h : matchesAt r b = 0) : layer r b b 0 = 2^(bridges r b) :=
  (own r b).1.trans (sizes h).1

end Ternary.Tropicbird
