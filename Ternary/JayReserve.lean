import Ternary.JayTargets

/-! A price of four on separated targets, without any singleton cap. -/
namespace Ternary.Jay
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem reserve_of_projected (h : Projected A) : ∃ R, Reserve A R := by
  obtain ⟨n,B,f,r,p,u⟩ := h
  refine ⟨Remain B f,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact rich_frame p (u.each _ ha).1
  · obtain ⟨a,b,c,z,ha,hb,hc,hz,o,t,w,x,y,g⟩ := group_size u.large
    have m (i) (hi : Solo B i) : Remain B f (f i) := ⟨i,hi,rfl⟩
    exact ⟨f a,f b,f c,f z,m a ha,m b hb,m c hc,m z hz,fun e => o (p.inj e),
      fun e => t (p.inj e),fun e => w (p.inj e),fun e => x (p.inj e),
      fun e => y (p.inj e),fun e => g (p.inj e)⟩
  · rintro _ ⟨a,ha,rfl⟩ s D q
    have g := ((u.each _ ha).2 _ (sponsors_frame p q)).1 (Nat.le_trans (singles_frame p a) s)
    simpa only [List.length_map] using g
  · rintro _ ⟨a,ha,rfl⟩ x D q
    have g := ((u.each _ ha).2 _ (sponsors_frame p q)).2
      (pure_of_separate (separate_frame p x))
    simpa only [List.length_map] using g
  obtain ⟨R,g⟩ := u.net
  obtain ⟨a,b,c,ha,hb,hc,x,y,z⟩ := net_targets g
  exact ⟨f a,f b,f c,expensive_frame g p u ha,expensive_frame g p u hb,
    expensive_frame g p u hc,fun e => x (p.inj e),fun e => y (p.inj e),fun e => z (p.inj e)⟩

theorem reserve (h : Mixed A M) (hp : A≠[]) (hn : A.length+M.length≤2^d) :
    ∃ R, Reserve A R := reserve_of_projected (core_of_mixed h hp hn)

theorem three_budget (h : Mixed A M) (hp : A≠[])
    (s : ∀ i, Rich A i → Separate A (Rich A) i)
    (w : ∀ i, Target A (Rich A) i → ∃ D, Sponsors A (Rich A) i D ∧ D.length≤3) :
    2^d<A.length+M.length := by
  apply Nat.lt_of_not_ge
  intro e
  obtain ⟨R,u⟩ := reserve h hp e
  obtain ⟨i,_,_,⟨⟨hi,j,hj,z⟩,_,v⟩,_⟩ := u.triple
  obtain ⟨D,x,g⟩ := w i ⟨u.rich i hi,j,u.rich j hj,z⟩
  have b := v D (fun y hy => x y (u.rich y hy))
    (fun a ha t y hy => s i (u.rich i hi) a ha t y (u.rich y hy))
  omega

end Ternary.Jay
