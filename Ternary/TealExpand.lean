import Ternary.TealPeel

namespace Ternary.Teal
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover Loon Parula
variable {d K C H p q : Nat} {L X E : List (Box d)} {U V Z Y : Weight d}

/-! The full price and hereditary mark expansion. -/

section
theorem afford (hC : 0<C) (hm : d*L.length≤C*2^d)
    (hb : H*C*census 1 1 Z+d*2^d*X.length ≤ d*2^d*L.length) :
    H*census 1 1 Z ≤ 4^d := by
  apply Nat.le_of_mul_le_mul_left _ hC
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]]
  have := Nat.mul_le_mul_right (2^d) hm
  grind

/-- The same list works for all future choices of the sublist or
of an upper-shadow majorant. -/
theorem expanding (hp : p*131<q*3186) :
    ∃ D H : Nat, ∀ {n C : Nat} {W : List (Box n)}, D≤n → Double W →
      0<C → n*W.length≤C*2^n →
      ∃ X : List (Box n), X.Sublist W ∧ p*2^n≤q*n*X.length ∧ Expands (H*C) X := by
  obtain ⟨D,H,hh⟩ := Parula.deletion (show (132*p+1)*131 < 132*q*3186 by omega)
  refine ⟨D,H,?_⟩
  intro n C W hd cov hC hm
  obtain ⟨X,u,z,hx,hl,hg,hs,hb⟩ := peel (H*C) W
  refine ⟨X,hx,?_,hl⟩
  have ha := afford hC hm hb
  have ht := hh hd cov hg hs
  rw [show 4^n=2^n*2^n by rw [←Nat.mul_pow]] at ha ht
  apply Nat.le_of_mul_le_mul_left _
    (show 0<132*2^n from Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  grind

theorem bare (h : Expands K X) (hd : 0<d) (hs : E.Sublist X) :
    2^d*E.length ≤ 6*K*census 1 1 (touch E) := by
  let f := touch E
  have ht : Shadow f (fun v => f v+Redpoll.fan f v) :=
    ⟨fun _ => Nat.le_add_right _ _,by
      intro v hv i
      have := Redpoll.ahead v f i
      omega⟩
  have hu := h E hs _ ht
  rw [census_add] at hu
  have hb := Nat.mul_le_mul_left K (Redpoll.fan_bound f)
  have hk := Nat.le_mul_of_pos_left (K*census 1 1 f) hd
  apply Nat.le_of_mul_le_mul_left _ hd
  change d * _ ≤ d*(6*K*census 1 1 f)
  grind
end

end Ternary.Teal
