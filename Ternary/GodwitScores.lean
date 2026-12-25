import Ternary.GodwitSheet

/-! Odd cells of two-coordinate projections and their joint row cost. -/
namespace Ternary.Godwit
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

def dots2 (L : List (Box d)) (F : Box d → Nat) (i j : Fin d) (v : Z) :=
  sum3 (fun w => face L F i j v w%2)

def area (L : List (Box d)) (F : Box d → Nat) (i j : Fin d) :=
  sum3 (dots2 L F i j)

theorem area_flip (L : List (Box d)) (F : Box d → Nat) (i j : Fin d) :
    area L F i j = area L F j i := by
  unfold area dots2 sum3
  simp only [face_flip L F i j]
  omega

theorem Thick.two (h : Thick F j) (L : List (Box d)) (i : Fin d) (v : Z) :
    dots2 L F i j v = 0 ∨ dots2 L F i j v = 2 := by
  have s := face_sum L F i j v 1 h
  simp only [dots2,sum3] at s ⊢; omega

theorem dots_live : 0 < dots2 L F i j v ↔ ∃ w, face L F i j v w % 2 = 1 := by
  constructor
  · intro p
    by_cases h : face L F i j v 0%2=1
    · exact ⟨0,h⟩
    by_cases g : face L F i j v 1%2=1
    · exact ⟨1,g⟩
    exact ⟨2,by simp only [dots2,sum3] at p; omega⟩
  · rintro ⟨w,s⟩
    have z := sum3ge (fun u => face L F i j v u % 2) w
    exact Nat.lt_of_lt_of_le (by change 0 < face L F i j v w%2; omega) z

theorem Sheet.scores (H : Sheet L F i j k) :
    area L F i j = 0 ∨ area L F i j = 4 ∨ area L F i j = 6 := by
  have r (v) : dots2 L F i j v = 2 → 4 ≤ area L F i j := by
    intro y
    obtain ⟨w,h⟩ := dots_live.mp (show 0 < dots2 L F i j v by omega)
    obtain ⟨p,q,s,t,u⟩ := other v
    have e := face_sum L F j i w 1 H.a
    rw [perm3 _ s t u,face_flip L F j i w v,face_flip L F j i w p,face_flip L F j i w q] at e
    unfold area
    rw [perm3 _ s t u]
    have := H.b.two L i p; have := H.b.two L i q
    have p1 : face L F i j p w%2 ≤ dots2 L F i j p := sum3ge (fun z => face L F i j p z%2) w
    have q1 : face L F i j q w%2 ≤ dots2 L F i j q := sum3ge (fun z => face L F i j q z%2) w
    omega
  have := H.b.two L i 0; have := H.b.two L i 1; have := H.b.two L i 2
  have := r 0; have := r 1; have := r 2
  unfold area sum3 at *; omega

theorem Sheet.dense (H : Sheet L F i j k) (p : area L F i j=6) (v : Z) :
    dots2 L F i j v=2 := by
  obtain ⟨a,b,h,g,t⟩ := other v
  have := H.b.two L i v; have := H.b.two L i a; have := H.b.two L i b
  unfold area at p
  rw [perm3 _ h g t] at p; omega

theorem Sheet.call (H : Sheet L F i j k) (p : 0<dots2 L F i j v) :
    3 ≤ freqAt L F i v := by
  obtain ⟨w,h⟩ := dots_live.mp p
  exact Nat.le_trans (H.odd h) (face_sub L F i j v w)

theorem Sheet.both (H : Sheet L F i j k) (p : 0<dots2 L F i j v) (q : 0<dots2 L F i k v) :
    4 ≤ freqAt L F i v := by
  obtain ⟨w,h⟩ := dots_live.mp p
  obtain ⟨u,g⟩ := dots_live.mp q
  have := H.odd h
  have := H.flip.odd g
  have := H.even v w u
  have := cells_mix L F i j k v w u
  have := cells_sub L F i j k v w u
  have := face_sub L F i j v w
  omega

end Ternary.Godwit
