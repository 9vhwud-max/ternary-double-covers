import Ternary.RowanShape

/-! A short list of the five-dimensional minima below the new price cut. -/
namespace Ternary.Rowan
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


set_option maxHeartbeats 16000000

open Yarrow

variable {L : List (Box 5)}

theorem anchor (h : Double L) (m : L.length = 41) :
    126 ≤ 9*C L 0 + 14*C L 1 + 8*C L 2 := by
  obtain ⟨i,j,e,q⟩ := concentrated h m
  have f := full_column h e
  have u := sumI_ge (Xi L) j
  rw [sum_Xi] at u
  omega

theorem at_five (h : Double L) (m : L.length = 41)
    (a : C L 0 = 0) (b : C L 1 = 5) : 11 ≤ C L 2 := by
  obtain ⟨i,j,e,q⟩ := concentrated h m
  have := sparse_column h a e 2 (by decide) (by omega)
  have := vol5 h
  omega

theorem at_seven (h : Double L) (m : L.length = 41)
    (a : C L 0 = 0) (b : C L 1 = 7) : 6 ≤ C L 2 := by
  obtain ⟨i,j,e,q⟩ := concentrated h m
  have := sparse_column h a e 1 (by decide) (by omega)
  have := vol5 h
  omega

def Nine (a b c t y z : Nat) : Prop :=
  a=0 ∧ b=3 ∧ c=14 ∧ t=5 ∧ y=14 ∧ z=5 ∨
  a=0 ∧ b=3 ∧ c=14 ∧ t=7 ∧ y=11 ∧ z=6 ∨
  a=0 ∧ b=3 ∧ c=14 ∧ t=9 ∧ y=8 ∧ z=7 ∨
  a=0 ∧ b=3 ∧ c=16 ∧ t=2 ∧ y=15 ∧ z=5 ∨
  a=0 ∧ b=5 ∧ c=11 ∧ t=6 ∧ y=14 ∧ z=5 ∨
  a=0 ∧ b=7 ∧ c=6 ∧ t=10 ∧ y=13 ∧ z=5 ∨
  a=0 ∧ b=9 ∧ c=1 ∧ t=14 ∧ y=12 ∧ z=5 ∨
  a=2 ∧ b=0 ∧ c=15 ∧ t=5 ∧ y=14 ∧ z=5 ∨
  a=2 ∧ b=2 ∧ c=10 ∧ t=9 ∧ y=13 ∧ z=5

private theorem screen_nine {a b c t y z : Nat}
    (m : a+b+c+t+y+z=41)
    (vol : a+2*b+4*c+8*t+16*y+32*z=486)
    (p : 6 ≤ 3*a+2*b)
    (layer : 90 ≤ 15*a+14*b+6*c)
    (column : 126 ≤ 9*a+14*b+8*c)
    (three : a=0 → b=3 → 14 ≤ c)
    (five : a=0 → b=5 → 11 ≤ c)
    (seven : a=0 → b=7 → 6 ≤ c)
    (gap : a=0 → b=3 → 52 ≤ 3*c+2*t)
    (fee : 690 ≤ 35*a+38*b+36*c+24*t)
    (low : 181*a+122*b+68*c+24*t < 1550) : Nine a b c t y z := by
  have cut : 73*a+42*b+16*c ≤ 429 := by omega
  have small : a=0 ∨ a=2 := by omega
  rcases small with rfl|rfl
  · have cases : b=3 ∨ b=5 ∨ b=7 ∨ b=9 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · have := three rfl rfl
      have := gap rfl rfl
      have : c=14 ∨ c=16 := by omega
      rcases this with rfl|rfl
      · have zc : z=5 ∨ z=6 ∨ z=7 := by omega
        rcases zc with e|e|e
        · refine .inl ⟨rfl,rfl,by omega,by omega,by omega,by omega⟩
        · refine .inr (.inl ⟨rfl,rfl,by omega,by omega,by omega,by omega⟩)
        · refine .inr (.inr (.inl ⟨rfl,rfl,by omega,by omega,by omega,by omega⟩))
      · refine .inr (.inr (.inr (.inl ⟨rfl,rfl,by omega,by omega,by omega,by omega⟩)))
    · have := five rfl rfl
      have : c=11 := by omega
      refine .inr (.inr (.inr (.inr (.inl ⟨rfl,rfl,by omega,by omega,by omega,by omega⟩))))
    · have := seven rfl rfl
      have : c=6 := by omega
      refine .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl,by omega,by omega,by omega,by omega⟩)))))
    · have : c=1 := by omega
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl,by omega,by omega,by omega,by omega⟩))))))
  · have cases : b=0 ∨ b=2 ∨ b=4 := by omega
    rcases cases with rfl|rfl|rfl
    · have : c=15 := by omega
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl,by omega,by omega,by omega,by omega⟩)))))))
    · have : c=10 := by omega
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨rfl,rfl,by omega,by omega,by omega,by omega⟩))))))))
    · omega

theorem nine (h : Double L) (m : L.length = 41)
    (low : 181*C L 0 + 122*C L 1 + 68*C L 2 + 24*C L 3 < 1550) :
    Nine (C L 0) (C L 1) (C L 2) (C L 3) (C L 4) (C L 5) :=
  screen_nine ((size5 L).trans m) (vol5 h) (layers5 h).1 (layers5 h).2.1
    (anchor h m) (fourteen h m) (at_five h m) (at_seven h m)
    (Zinc.rank_gap h) (lift_three h) low

theorem minimum_price (h : Double L) (m : L.length = 41) :
    1438 ≤ 181*C L 0 + 122*C L 1 + 68*C L 2 + 24*C L 3 := by
  apply Classical.byContradiction; intro b
  have := nine h m (by omega)
  unfold Nine at this
  omega

theorem all_prices (h : Double L) :
    9310 ≤ 192*L.length + 181*C L 0 + 122*C L 1 + 68*C L 2 + 24*C L 3 := by
  have e := five_exact.2 L h
  by_cases u : L.length = 41
  · have := minimum_price h u; omega
  have := over_min h (by omega)
  omega

theorem peak (h : Double L) (m : L.length = 41) :
    marks L ≤ 126 ∨
      (C L 0=0 ∧ C L 1=3 ∧ C L 2=14 ∧ C L 3=5 ∧ C L 4=14 ∧ C L 5=5) := by
  have := size5 L
  have := vol5 h
  have := lift_three h
  by_cases b : 181*C L 0 + 122*C L 1 + 68*C L 2 + 24*C L 3 < 1550
  · have := nine h m b
    unfold Nine at this
    unfold marks
    omega
  unfold marks
  omega

theorem max_marks (h : Double L) (m : L.length = 41) :
    marks L ≤ 127 := by
  have := peak h m
  unfold marks at *
  omega

end Ternary.Rowan
