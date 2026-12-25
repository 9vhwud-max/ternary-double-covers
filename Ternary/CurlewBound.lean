import Ternary.CurlewCentre

/-! The six-dimensional depth floor rises from twenty-four to twenty-five. -/
namespace Ternary.Curlew
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Egret Stilt
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
theorem narrow {a b c : Nat}
    (l : 6570≤821*a+946*b+212*c) (u : 1341*a+802*b+308*c≤8154)
    (m : (a+2*b+4*c)%8=2) :
    (a=0 ∧ ((b=5 ∧ (c=10 ∨ c=12)) ∨ (b=7 ∧ (c≤3 ∨ c=5 ∨ c=7)) ∨
      (b=9 ∧ (c=0 ∨ c=2)))) ∨ (a=2 ∧ ((b=4 ∧ c=6) ∨ (b=6 ∧ c=1))) := by
  have : a=0 ∨ a=2 := by
    have v : a=0 ∨ a=2 ∨ a=4 ∨ a=6 := by omega
    rcases v with e|e|e|e
    · exact .inl e
    · exact .inr e
    · have : b=1 ∨ b=3 := by omega
      rcases this with rfl|rfl <;> omega
    omega
  rcases this with rfl|rfl
  · have : b=3 ∨ b=5 ∨ b=7 ∨ b=9 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> omega
  have : b=4 ∨ b=6 := by omega
  rcases this with rfl|rfl <;> omega

theorem beyond (h : Double A) :
    129*C A 0+98*C A 1+68*C A 2+40*C A 3+16*C A 4≠2226 := by
  intro e
  have top : 213*C A 0+146*C A 1+84*C A 2+32*C A 3≤2058 := by
    have := Canary.section_price Canary.five h; omega
  have lo : 2622≤289*C A 0+246*C A 1+100*C A 2+28*C A 3 := by
    have := Egret.charge h; omega
  have u : 1341*C A 0+802*C A 1+308*C A 2≤8154 := by
    have := (Petrel.six h).1; omega
  have l : 6570≤821*C A 0+946*C A 1+212*C A 2 := by omega
  have m := mod32 h
  rcases narrow l u (by omega) with ⟨a,⟨b,c|c⟩|⟨b,c|c|c⟩|⟨b,c|c⟩⟩|⟨a,p⟩
  · have := ten_pairs h a b c; omega
  · have := twelve_pairs h a b c; omega
  · have := Avocet.seven (by decide) h a b; omega
  · have := five_pairs h a b c; omega
  · have := seven_pairs h a b c; omega
  · have := nine_small h a b c; omega
  · have := nine_pairs h a b c; omega
  · have := Egret.middle h (.inl a); omega

theorem six_price (h : Double A) :
    2258≤129*C A 0+98*C A 1+68*C A 2+40*C A 3+16*C A 4 := by
  have D := Skylark.depth_identity h
  unfold Skylark.phi at D
  have := Drake.six_price h
  have := beyond h; omega

open Larch Wigeon Falcon Dunlin

theorem six : Depth 6 25 := by
  intro B h
  change Skylark.W B+25≤10*B.length
  have := six_price h
  have D := Skylark.depth_identity h
  unfold Skylark.phi at D
  omega

end Ternary.Curlew
