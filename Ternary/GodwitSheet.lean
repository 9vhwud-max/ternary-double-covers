import Ternary.DunlinBurden

/-! Parity tables on three pair sides, with arbitrary occurrence weights. -/
namespace Ternary.Godwit
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

def tap (F : Box d → Nat) (i : Fin d) (v : Z) := fun b => F b * touch b i v

def cells (L : List (Box d)) (F : Box d → Nat) (i j k : Fin d) (v w u : Z) :=
  face L (tap F i v) j k w u

def Thick (F : Box d → Nat) (i : Fin d) := ∀ b, F b≠0 → wide b i=1

structure Sheet (L : List (Box d)) (F : Box d → Nat) (i j k : Fin d) : Prop where
  a : Thick F i
  b : Thick F j
  c : Thick F k
  even : ∀ v w u, cells L F i j k v w u % 2 = 0

theorem Thick.tap_at (h : Thick F i) (j : Fin d) (w : Z) : Thick (tap F j w) i := by
  intro x p; apply h; intro q
  simp [tap,q] at p

theorem cells12 (L : List (Box d)) (F : Box d → Nat) (i j k : Fin d) (v w u : Z) :
    cells L F i j k v w u=cells L F j i k w v u := by
  unfold cells face tap
  apply same; intro x _
  rw [Nat.mul_right_comm (F x)]

theorem Sheet.swap (H : Sheet L F i j k) : Sheet L F j i k := by
  exact ⟨H.b,H.a,H.c,fun w v u => by rw [cells12]; exact H.even v w u⟩

theorem Sheet.flip (H : Sheet L F i j k) : Sheet L F i k j := by
  refine ⟨H.a,H.c,H.b,?_⟩
  intro v u w
  unfold cells
  rw [face_flip]; exact H.even v w u

theorem Sheet.roll (H : Sheet L F i j k) : Sheet L F j k i := H.swap.flip

theorem freq_sub (L : List (Box d)) (F : Box d → Nat) (i : Fin d) (v : Z) :
    freqAt L F i v ≤ total L F := by
  have := split_total L F i v; omega

theorem face_sub (L : List (Box d)) (F : Box d → Nat) (i j : Fin d) (v w : Z) :
    face L F i j v w ≤ freqAt L F i v := freq_sub L (tap F i v) j w

theorem cells_sub (L : List (Box d)) (F : Box d → Nat) (i j k : Fin d) (v w u : Z) :
    cells L F i j k v w u ≤ face L F i j v w := face_sub L (tap F i v) j k w u

theorem cells_mix (L : List (Box d)) (F : Box d → Nat) (i j k : Fin d) (v w u : Z) :
    face L F i j v w + face L F i k v u ≤
    freqAt L F i v + cells L F i j k v w u := by
  unfold cells face freqAt tap
  rw [← total_plus,← total_plus]
  apply total_le; intro x _
  rcases hit_bit x j w with a|a <;> rcases hit_bit x k u with b|b <;>
    simp only [a,b,Nat.mul_zero,Nat.mul_one] <;> omega

theorem Sheet.odd (H : Sheet L F i j k) (s : face L F i j v w % 2 = 1) :
    3 ≤ face L F i j v w := by
  have z (u) := cells_sub L F i j k v w u
  have r : sum3 (cells L F i j k v w) = 2*face L F i j v w :=
    face_sum L (tap F i v) j k w 1 (H.c.tap_at i v)
  have := H.even v w 0; have := H.even v w 1; have := H.even v w 2
  have := z 0; have := z 1; have := z 2
  unfold sum3 at r; omega

end Ternary.Godwit
