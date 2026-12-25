import Ternary.GodwitScores

/-! A full six-cell projection needs six occurrences. -/
namespace Ternary.Godwit
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

theorem face_low (L : List (Box d)) (F : Box d → Nat) (i j : Fin d) (v w : Z) :
    freqAt L F i v + freqAt L F j w ≤ total L F + face L F i j v w := by
  unfold face freqAt
  rw [← total_plus,← total_plus]
  apply total_le; intro x _
  rcases hit_bit x i v with a|a <;> rcases hit_bit x j w with b|b <;>
    simp only [a,b,Nat.mul_zero,Nat.mul_one] <;> omega

theorem Sheet.premium (H : Sheet L F i j k) (p : 0<dots2 L F i j v)
    (m : total L F ≤ 5) (s : ∀ w, 3 ≤ freqAt L F j w) :
    4 ≤ freqAt L F i v := by
  have u (w : Z) : 1+2*(face L F i j v w%2) ≤ face L F i j v w := by
    have := H.call p
    have := face_low L F i j v w
    have := s w
    have := H.odd (v:=v) (w:=w)
    omega
  have := u 0; have := u 1; have := u 2
  have e := face_sum L F i j v 1 H.b
  have b := H.b.two L i v
  simp only [dots2,sum3] at p b e
  omega

theorem Sheet.six (H : Sheet L F i j k) (p : area L F i j=6) :
    6 ≤ total L F := by
  apply Nat.le_of_not_lt; intro bad
  have q : ∀ w, 3 ≤ freqAt L F j w := by
    intro w
    rw [area_flip] at p
    exact H.swap.call (by rw [H.swap.dense p]; decide)
  have r (v) := H.premium (v:=v) (by rw [H.dense p]; decide) (by omega) q
  have := r 0; have := r 1; have := r 2
  have f := mass_at L F i 1 H.a
  unfold sum3 at f; omega

theorem Sheet.spread (H : Sheet L F i j k) (p : 0<area L F j k) (v : Z) :
    freqAt L F i v < total L F := by
  have t := freq_sub L F i v
  apply Nat.lt_of_not_ge; intro r
  have e : ∀ x ∈ L, F x * touch x i v=F x := by
    intro y hy
    refine flawless (fun x _ => ?_) (Nat.le_antisymm t r) hy
    rcases hit_bit x i v with a|a <;> simp [a]
  have z (w u) : face L F j k w u%2=0 := by
    have y : face L F j k w u=cells L F i j k v w u := by
      unfold cells face tap
      apply same; intro x h; rw [e x h]
    rw [y]; exact H.even v w u
  simp only [area,dots2,sum3,z] at p
  omega

theorem Sheet.unit (H : Sheet L F i j k) (p : 0<area L F i j) :
    3 ≤ total L F := by
  have a : ∃ v, 0<dots2 L F i j v := by
    by_cases x : 0<dots2 L F i j 0
    · exact ⟨0,x⟩
    by_cases y : 0<dots2 L F i j 1
    · exact ⟨1,y⟩
    exact ⟨2,by unfold area sum3 at p; omega⟩
  obtain ⟨v,t⟩ := a
  exact Nat.le_trans (H.call t) (freq_sub L F i v)

theorem Sheet.cross (H : Sheet L F i j k) (p : 0<area L F i j) (q : 0<area L F i k) :
    ∃ v, 4 ≤ freqAt L F i v := by
  have x := H.scores
  have y := H.flip.scores
  have a (v : Z) : dots2 L F i j v+dots2 L F i k v≤2 ∨ 4 ≤ freqAt L F i v := by
    have := H.b.two L i v; have := H.c.two L i v
    have := H.both (v:=v)
    omega
  have := a 0; have := a 1; have := a 2
  by_cases t : 4 ≤ freqAt L F i 0
  · exact ⟨0,t⟩
  by_cases r : 4 ≤ freqAt L F i 1
  · exact ⟨1,r⟩
  exact ⟨2,by unfold area sum3 at x y p q; omega⟩

end Ternary.Godwit
