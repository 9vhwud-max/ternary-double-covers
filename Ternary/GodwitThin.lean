import Ternary.GodwitRich

/-! Two thin axes force two disjoint pairs of occurrences away from the full sheet. -/
namespace Ternary.Godwit
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

theorem Sheet.hole (H : Sheet L F i j k) (e : freqAt L F i v=2) :
    ∃ u, face L F i j v u=0 := by
  have q := face_sum L F i j v 1 H.b
  have r (w) : face L F i j v w=0 ∨ face L F i j v w=2 := by
    have := face_sub L F i j v w
    have := H.odd (v:=v) (w:=w)
    omega
  have := r 0; have := r 1; have := r 2
  unfold sum3 at q
  by_cases a : face L F i j v 0=0
  · exact ⟨0,a⟩
  by_cases b : face L F i j v 1=0
  · exact ⟨1,b⟩
  exact ⟨2,by omega⟩

theorem FiveWay.cross_zero (H : FiveWay L F i j k) (e : freqAt L F i v=2)
    (f : freqAt L F j w=2) : face L F i j v w=0 := by
  obtain ⟨y,h⟩ := H.toSheet.hole e
  by_cases z : y=w
  · rwa [z] at h
  obtain ⟨s,b,c⟩ : ∃ s : Z, s≠w ∧ y≠s :=
    (by decide : ∀ y w : Z, y≠w → ∃ s : Z, s≠w ∧ y≠s) y w z
  have a := mass_at L F j 1 H.b
  rw [perm3 _ z b c,H.size] at a
  have := H.swap.range s
  have := face_low L F i j v y; have := H.size
  omega

theorem zero_at {x : Box d} (h : face L F i j v w=0)
    (hx : x ∈ L) (e : F x≠0) (r : touch x i v=1) : touch x j w=0 := by
  unfold face at h
  have t := term hx (fun y => F y * touch y i v * touch y j w)
  rw [r,Nat.mul_one,h] at t
  rcases hit_bit x j w with a|a
  · exact a
  rw [a,Nat.mul_one] at t; omega

theorem FiveWay.shared (H : FiveWay L F i j k) (e : freqAt L F i v=2)
    (f : freqAt L F j w=2) (p : face L F i k v u=0) :
    dots2 L F k j u=0 := by
  have z := H.cross_zero e f
  have ev (x : Z) : face L F k j u x % 2 = 0 := by
    by_cases hx : x=w
    · subst x
      have := face_sub L F j k w u
      have := H.roll.toSheet.odd (v:=w) (w:=u)
      rw [face_flip]; omega
    have le : face L F j k x u + freqAt L F i v ≤ freqAt L F j x := by
      unfold face freqAt
      rw [← total_plus]; apply total_le; intro y hy
      by_cases r : F y=0
      · simp [r]
      rcases hit_bit y i v with s|s
      · rcases hit_bit y k u with m|m <;> simp [s,m]
      have b := zero_at z hy r s
      have c := zero_at p hy r s
      obtain ⟨l,lw,xl⟩ : ∃ l : Z, l≠w ∧ x≠l :=
        (by decide : ∀ x w : Z, x≠w → ∃ l : Z, l≠w ∧ x≠l) x w hx
      have a : sum3 (touch y j)=1+wide y j := side_mass (axis y j)
      rw [perm3 _ hx lw xl,H.b y r,b] at a
      have := hit_bit y j l
      have d : touch y j x = 1 := by have := hit_bit y j x; omega
      simp [s,d,c]
    have := H.swap.range x
    have := H.roll.toSheet.odd (v:=x) (w:=u)
    rw [face_flip]; omega
  simp only [dots2,sum3,ev]

end Ternary.Godwit
