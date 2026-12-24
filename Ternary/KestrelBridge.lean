import Ternary.KestrelPool

/-! A small box with a front pair must meet the unselected point. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

theorem side_witness (x : Box 6) (s : I) : ∃ u, ht x s u=1 := by
  have d := hit_sum x s
  unfold sum3 at d
  rcases hit_cases x s 0 with z|z
  · rcases hit_cases x s 1 with e|e
    · exact ⟨2,by have := hit_cases x s 2; omega⟩
    exact ⟨1,e⟩
  exact ⟨0,z⟩

theorem intersect (x y : Box 6) (a : bit x s=1) (b : bit y s=1) :
    ∃ i, ht x s i=1 ∧ ht y s i=1 := by
  have e : ∀ m n : Letter, ∃ i : Letter, i≠m ∧ i≠n := by decide +kernel
  unfold ht; unfold bit at a b
  cases f : axis x s with
  | one => simp [f,isPair] at a
  | omitOne m =>
    cases g : axis y s with
    | one => simp [g,isPair] at b
    | omitOne n =>
      obtain ⟨i,u,v⟩ := e m n
      exact ⟨i,by simp [Side.hit,u],by simp [Side.hit,v]⟩

theorem branch_rot (s t j : I) : branch s t j = branch t j s := by
  unfold branch; rw [front_rot s t j,low_rot s t j]

theorem root_rot (L : List (Box 6)) (o : I → Letter) (s t j : I) :
    root L o s t j = root L o t j s := by
  unfold root atZero; rw [cell_rot L s t j,core_rot s t j]

theorem side_single (h : Block L o true s t j) {x : Box 6} (p : x∈L)
    (l : low s t j x=1) (b : bit x s=1) :
    ht x t (o t)=1 ∧ ht x j (o j)=1 := by
  obtain ⟨u,e⟩ := side_witness x t
  obtain ⟨v,d⟩ := side_witness x j
  have m : u=o t := by
    by_cases n : u=o t
    · exact n
    rw [low_rot s t j] at l
    have := ((J_seen h.rot p n e).2.2 l).2
    omega
  have k : v=o j := by
    by_cases n : v=o j
    · exact n
    rw [low_rot s t j,low_rot t j s] at l
    have := ((J_seen h.rot.rot p n d).2.2 l).1
    omega
  rw [← m,← k]; exact ⟨e,d⟩

theorem bridge (h : Block L o true s t j) {x : Box 6} (p : x∈L)
    (l : low s t j x=1) (b : bit x s=1) :
    ht x s (o s)=1 ∧ ht x t (o t)=1 ∧ ht x j (o j)=1 := by
  obtain ⟨a,d⟩ := side_single h p l b
  refine ⟨?_,a,d⟩
  rcases hit_cases x s (o s) with e|e
  · have z : root L o s t j=0 := by
      apply Sora.vanish; intro y py
      by_cases c : core s t j y=0
      · simp [c]
      rcases hit_cases y t (o t) with m|m
      · simp [m]
      rcases hit_cases y j (o j) with n|n
      · simp [n]
      have r := (flag3 _ _ _ _ (core_flag y c).1).1
      obtain ⟨i,g,k⟩ := intersect x y b r
      have no : i≠o s := by intro f; rw [f,e] at g; contradiction
      have u : 0 < deg o s t j i (o t) (o j) := (deg_pos _ _ _ _ _ _ _).mpr (.inl no)
      have v := (weak_of_low h p l u g a d).2
      have := term_cell py k m n (core s t j); omega
    have r : spots L o s t j 1=0 := by
      have g := J_cases h
      unfold root at z
      rcases g with g|g|g|g <;> omega
    obtain ⟨i,g,k⟩ := meet x b o
    have y : deg o s t j i (o t) (o j)=1 := by simp [deg,selected,g]
    have f := (weak_of_low h p l (Nat.lt_of_lt_of_eq (by decide : 0<1) y.symm) k a d).1
    have w := layer_ge o s t j i (o t) (o j) 1 y (weak L s t j)
    unfold spots at r; omega
  exact e

end Ternary.Kestrel
