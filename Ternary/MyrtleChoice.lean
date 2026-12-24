import Ternary.MyrtleCell

/-! A child of a blank axis chooses one expensive support for each noncentral direction. -/
namespace Ternary.Myrtle
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

structure Bid (L : List (Box d)) (i j k : Fin d) (v : Z) : Prop where
  distinct : Distinct i j k
  pivot : Xi L i = 0
  source : Y L i j v = 0
  price : 3 ≤ tip L i j k v
  signal : Y L i k v = 0 → ∃ w, points L i j v w = 0 ∧ row L i j k v w % 2 = 1

theorem Base.find_bid (H : Base L) (hi : Xi L i = 0) (ij : i ≠ j) (v : Z)
    (e : Y L i j v = 0) : ∃ k, Bid L i j k v := by
  have ps := points_sum L ij v
  have lo := H.tight hi v
  have off : ∃ w, points L i j v w = 0 := by
    unfold sum3 at ps
    by_cases a : points L i j v 0 = 0
    · exact ⟨0,a⟩
    by_cases b : points L i j v 1 = 0
    · exact ⟨1,b⟩
    exact ⟨2,by omega⟩
  by_cases goal : ∃ k, Distinct i j k ∧ Y L i k v ≠ 0 ∧ 3 ≤ tip L i j k v
  · obtain ⟨k,sk,hk,pk⟩ := goal
    exact ⟨k,sk,hi,e,pk,fun z => (hk z).elim⟩
  have good : ∃ w, points L i j v w = 0 ∧
      ∀ k, Y L i k v ≠ 0 → row L i j k v w % 2 ≠ 1 := by
    by_cases cx : ∃ s, Y L i s v ≠ 0
    · obtain ⟨s,hs⟩ := cx
      have rs := H.ytype hi s v
      have is : i ≠ s := by intro t; subst s; exact hs (y_self L i v)
      have js : j ≠ s := by intro t; subst s; contradiction
      have ds : Distinct i j s := ⟨ij,is,js⟩
      have top : 3 > tip L i j s v := Nat.lt_of_not_ge fun z => goal ⟨s,ds,hs,z⟩
      have hg : Y L i s v ≤ first L i v := sumI_ge (fun k => Y L i k v) s
      have p (w : Z) : points L i j v w = 0 := by
        have := sum3ge (points L i j v) w; omega
      have t : ∃ w, row L i j s v w % 2 ≠ 1 := by
        apply Classical.byContradiction; intro no
        have q (w : Z) : 3 ≤ row L i j s v w := by
          have h : row L i j s v w % 2 = 1 := Classical.byContradiction fun b => no ⟨w,b⟩
          have := no_unit H.cov ds (p w)
          omega
        have a := H.row_sum ds v
        unfold sum3 at a
        have := q 0
        have := q 1
        have := q 2
        omega
      obtain ⟨w,hw⟩ := t
      refine ⟨w,p w,?_⟩; intro k hk
      by_cases z : k=s
      · subst k; exact hw
      have g : Y L i k v + Y L i s v ≤ first L i v := sum_two_le (fun k => Y L i k v) z
      omega
    obtain ⟨w,hw⟩ := off
    exact ⟨w,hw,fun k hk => (cx ⟨k,hk⟩).elim⟩
  obtain ⟨w,p,r⟩ := good
  obtain ⟨k,hk⟩ := find_odd _ (row_odd H.cov ij v w p)
  have ik : i ≠ k := by intro a; rw [row_self _ _ _ _ _ _ (.inl a.symm)] at hk; contradiction
  have jk : j ≠ k := by intro a; rw [row_self _ _ _ _ _ _ (.inr a.symm)] at hk; contradiction
  have s : Distinct i j k := ⟨ij,ik,jk⟩
  have ek : Y L i k v = 0 := Classical.byContradiction fun he => r k he hk
  have := no_unit H.cov s p
  have := (H.row_parts s v w).2
  have := row_part_cap L i j k v w
  exact ⟨k,s,hi,e,by omega,fun _ => ⟨w,p,hk⟩⟩

theorem Bid.common (a : Bid L i j k v) (H : Base L) (z : Y L i k v = 0)
    (p : tip L i j k v ≤ 3) :
    ∃ w, points L i j v w = 0 ∧ face L (cube i j k) i j v w = 3 := by
  obtain ⟨w,pp,r⟩ := a.signal z
  have := no_unit H.cov a.distinct pp
  have := (H.row_parts a.distinct v w).2
  have := row_part_cap L i j k v w
  exact ⟨w,pp,by omega⟩

theorem face_union (L : List (Box d)) (i j k : Fin d) (v w u : Z) :
    face L (cube i j k) i j v w + face L (cube i j k) i k v u ≤
      tip L i j k v + dots L i j k v w u := by
  unfold face tip freqAt dots
  rw [← total_plus,← total_plus]
  apply total_le; intro b _
  have := hit_bit b i v
  have := hit_bit b j w
  have := hit_bit b k u
  unfold cube
  grind

theorem reciprocal (H : Base L) (a : Bid L i j k v) (b : Bid L i k j v) :
    4 ≤ tip L i j k v := by
  by_cases p : 3 < tip L i j k v
  · omega
  obtain ⟨w,pw,r⟩ := a.common H b.source (by omega)
  obtain ⟨u,_,t⟩ := b.common H a.source (by rw [tip_rev]; omega)
  rw [cube23] at t
  have c := face_union L i j k v w u
  have := dots_cap L a.distinct v w u
  have := (H.row_parts a.distinct v w).2
  have := b.source
  have := dots_even H.cov a.distinct.1 a.distinct.2.1 a.distinct.2.2 v w u
  omega

end Ternary.Myrtle
