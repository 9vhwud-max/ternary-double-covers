import Ternary.TropicbirdConvex

/-! Reserving the whole diagonal term before summing. -/
namespace Ternary.Tropicbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

/-- Preserve the whole contribution from one distinguished occurrence. -/
theorem reserve {f g : α → Nat} {A : List α} {i : α} (hi : i ∈ A)
    (le : ∀ j, f j ≤ g j) (zero : f i = 0) :
    total A f + g i ≤ total A g := by
  induction A with
  | nil => contradiction
  | cons a A ih =>
    rw [total_cons,total_cons]
    rcases List.mem_cons.mp hi with e|m
    · subst a
      have := total_le A f g (fun j _ => le j)
      omega
    · have := ih m
      have := le a
      omega

theorem distinguished {f g : Box d → Nat} (ha : a ∈ L)
    (le : ∀ c, f c ≤ g c) (zero : f a.1 = 0) :
    weighted L f + units a * g a.1 ≤ weighted L g :=
  reserve (f := fun b => units b * f b.1) ha
    (fun b => Nat.mul_le_mul_left _ (le b.1)) (by simp [zero])

theorem total_convex (ha : a ∈ L) (h : matchesAt r a.1 = 0) (t : Nat) :
    let z := fun j => weighted L fun c => layer r a.1 c j
    2*t*z 1 + units a * (t*(t+1)*2^(bridges r a.1)) ≤
      2*z 2 + t*(t+1)*z 0 + 2*t*grant L r a.1 := by
  have u := distinguished ha (fun c => convex_all r a.1 c t)
    (by rw [(own r a.1).2.1,Nat.mul_zero])
  have e : edge r a.1 a.1 = 0 := by simp [edge,h]
  simp only [wplus,wscale,e,(own r a.1).2.2,mass_self h,Nat.mul_zero,
    Nat.add_zero,Nat.zero_add] at u
  exact u

/-- The local first-boundary budget, with a freely chosen parameter t. -/
theorem row (q : Twice L) (ha : a ∈ L) (h : matchesAt r a.1 = 0) (t : Nat) :
    let k := bridges r a.1
    let m := 2^k
    4*t*k*m + 2*t*(t+1)*units a*m + k*m ≤
      k*k*m + 4*t*(t+1)*m + 4*t*grant L r a.1 := by
  obtain ⟨p,u,v⟩ := ledger q h
  have z := total_convex ha h t
  dsimp only at z p u v ⊢
  rw [p,u] at z
  generalize bridges r a.1 = k at *
  generalize 2^k = m at *
  grind

end Ternary.Tropicbird
