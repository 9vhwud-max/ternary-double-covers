import Ternary.YarrowThree

/-! Only seven possible exceptions to the price at 6622. -/
namespace Ternary.Yarrow
open Lower Chart Joint Xylem
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

def Seven (m a b c t : Nat) : Prop :=
  m = 41 ∧ a = 0 ∧ b = 3 ∧
    ((c = 8 ∧ (t = 14 ∨ t = 16 ∨ t = 18)) ∨
     (c = 10 ∧ (t = 9 ∨ t = 11 ∨ t = 13)) ∨
     (c = 12 ∧ t = 6))

def fee5 (k : Nat) : Nat := [309,250,196,152,128,128].getD k 128

theorem price5 (L : List (Box 5)) :
    total L (fun b => fee5 (pairs b)) =
      128*L.length+181*C L 0+122*C L 1+68*C L 2+24*C L 3 := by
  rw [sum5, ← size5 L]
  change 309*C L 0+250*C L 1+196*C L 2+152*C L 3+128*C L 4+128*C L 5 = _
  omega

theorem squeeze {m a b c t r z : Nat}
    (vol : a+2*b+4*c+8*t+16*r+32*z = 486) (lo : 41 ≤ m)
    (top : 6 ≤ 3*a+2*b) (next : 90 ≤ 15*a+14*b+6*c)
    (new : 690 ≤ 35*a+38*b+36*c+24*t)
    (b3 : a=0 → b=3 → 8 ≤ c) (b5 : a=0 → b=5 → 6 ≤ c)
    (b7 : a=0 → b=7 → 4 ≤ c) (gap : a=0 → b=3 → c=8 → 14 ≤ t)
    (bad : 128*m+181*a+122*b+68*c+24*t < 6622) : Seven m a b c t := by
  have cut : 73*a+42*b+16*c+64*m ≤ 2965 := by omega
  have aa : a=0 := by
    have : a=0 ∨ a=2 ∨ a=4 := by omega
    rcases this with e|e|e
    · exact e
    · have bb : b=0 ∨ b=2 ∨ b=4 := by omega
      rcases bb with h|h|h
      · have : c=11 := by omega
        omega
      · have : c=6 := by omega
        omega
      · have : c=1 := by omega
        omega
    · omega
  subst a
  have bb : b=3 ∨ b=5 ∨ b=7 := by omega
  rcases bb with rfl|rfl|rfl
  · have := b3 rfl rfl
    have u := gap rfl rfl
    have cc : c=8 ∨ c=10 ∨ c=12 := by omega
    rcases cc with rfl|rfl|rfl
    · have h8 := u rfl
      unfold Seven; omega
    · unfold Seven; omega
    · unfold Seven; omega
  · have := b5 rfl rfl
    have : c=7 := by omega
    omega
  · have := b7 rfl rfl
    omega

theorem seven {L : List (Box 5)} (h : Double L)
    (bad : total L (fun b => fee5 (pairs b)) < 6622) :
    Seven L.length (C L 0) (C L 1) (C L 2) (C L 3) := by
  rw [price5] at bad
  obtain ⟨p,q,_⟩ := layers5 h
  obtain ⟨a,b,c⟩ := sparse h (by decide)
  exact squeeze (vol5 h) (five_exact.2 L h) p q (lift_three h) a b c (five_gap h) bad

theorem over_min {L : List (Box 5)} (h : Double L) (hm : 42 ≤ L.length) :
    6622 ≤ 128*L.length+181*C L 0+122*C L 1+68*C L 2+24*C L 3 := by
  rw [← price5 L]
  apply Nat.le_of_not_gt
  intro bad
  exact (by have := (seven h bad).1; omega)

end Ternary.Yarrow
