import Ternary.AvocetCap

/-! Eliminating the rank-four cost before rounding, and retaining it for the last residue. -/
namespace Ternary.Avocet
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096


theorem last_two {c t e : Nat}
    (v : (6+4*c+8*t+16*e)%32=6)
    (cap : 15295798*3+9552858*c+4375206*t+1072512*e ≤ 472453506)
    (p : 6804 ≤ 420+105*c+66*t+24*e)
    (r : (c=16 ∧ t=44) ∨ (c=18 ∧ t=37)) : False := by
  rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem small_list {b c t : Nat}
    (lo : 3 ≤ b) (h5 : b=5 → 14 ≤ c) (h7 : b=7 → 9 ≤ c+2)
    (v : (2*b+4*c+8*t)%16=6)
    (p : 162 ≤ 22*b+6*c)
    (q : 972 ≤ 52*b+27*c+9*t)
    (r : 648 ≤ 32*b+19*c+6*t)
    (s : 9039478*b+4860618*c+1425798*t ≤ 168396354) :
    b=3 ∧ ((c=16 ∧ t=44) ∨ (c=18 ∧ t=37)) := by
  have u : 7213806*b+5249016*c ≤ 129691530 := by omega
  have w : 8611332*b+2073546*c ≤ 86461020 := by omega
  rcases (show b=3 ∨ b=5 ∨ b=7 ∨ b=9 by omega) with rfl|rfl|rfl|rfl
  · rcases (show c=16 ∨ c=18 ∨ c=20 by omega) with rfl|rfl|rfl
    · have : 43 ≤ t ∧ t ≤ 44 := by omega
      omega
    · have : t=37 := by omega
      omega
    · omega
  · have := h5 rfl
    rcases (show c=15 ∨ c=17 by omega) with rfl|rfl <;> omega
  · have := h7 rfl
    rcases (show c=8 ∨ c=10 ∨ c=12 by omega) with rfl|rfl|rfl <;> omega
  · rcases (show c=1 ∨ c=3 by omega) with rfl|rfl <;> omega

theorem contradiction9 {a b c t e : Nat}
    (lo : 6 ≤ 3*a+2*b) (h5 : a=0 → b=5 → 14 ≤ c)
    (h7 : a=0 → b=7 → 9 ≤ c+2)
    (v : (a+2*b+4*c+8*t+16*e)%32=6)
    (p6 : 6804 ≤ 126*a+140*b+105*c+66*t+24*e)
    (p7 : 972 ≤ 54*a+52*b+27*c+9*t)
    (p8 : 162 ≤ 27*a+22*b+6*c)
    (l : 648 ≤ 36*a+32*b+19*c+6*t)
    (cap : 22813623*a+15295798*b+9552858*c+4375206*t+1072512*e ≤ 472453506) :
    False := by
  have zero : a=0 := by omega
  subst a
  have s : 9039478*b+4860618*c+1425798*t ≤ 168396354 := by omega
  obtain ⟨rfl,g⟩ := small_list (b:=b) (c:=c) (t:=t) (by omega)
    (h5 rfl) (h7 rfl) (by omega) (by omega) (by omega) (by omega) s
  exact last_two (e:=e) (by omega) (by omega) (by omega) g

end Ternary.Avocet
