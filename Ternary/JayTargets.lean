import Ternary.JayLift

/-! Three directions which receive arrows in the same projection. -/
namespace Ternary.Jay
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def Target (A : List (Box d)) (R : Fin d → Prop) (i : Fin d) :=
  R i ∧ ∃ j, R j ∧ Joint A j i

def Three (R : Fin d → Prop) :=
  ∃ i j k, R i ∧ R j ∧ R k ∧ i≠j ∧ i≠k ∧ j≠k

theorem net_targets {R : Fin d → Prop} (g : Network A R) : Three (Target A R) := by
  obtain ⟨a,_,_,_,ha,_⟩ := g.four
  obtain ⟨i,_,hi,_,_,_,arr,_⟩ := g.local_test _ ha
  obtain ⟨j,k,hj,hk,ne,ik,b,c⟩ := g.local_test _ hi
  refine ⟨i,j,k,⟨hi,a,ha,arr⟩,⟨hj,i,hi,b⟩,⟨hk,?_⟩,joint_ne b,ik,ne⟩
  rcases c with e|⟨e,_⟩
  · exact ⟨i,hi,e⟩
  exact ⟨j,hj,(report e).2⟩

def Expensive (A : List (Box d)) (R : Fin d → Prop) (i : Fin d) :=
  Target A R i ∧ 3≤singlesAt A i ∧
    ∀ D, Sponsors A R i D → Separate A R i → 4≤D.length

structure Reserve (A : List (Box d)) (R : Fin d → Prop) : Prop where
  rich : ∀ i, R i → Rich A i
  four : Four R
  prices : ∀ i, R i → singlesAt A i≤8 → ∀ D, Sponsors A R i D → 3≤D.length
  firm_prices : ∀ i, R i → Separate A R i → ∀ D, Sponsors A R i D → 4≤D.length
  triple : Three (Expensive A R)

variable {n : Nat} {B : List (Box (n+1))} {f : Fin (n+1) → Fin d}
  {r : Box d → Box (n+1)} {a : Fin (n+1)}

theorem expensive_frame {R : Fin (n+1) → Prop} (g : Network B R) (p : Frame A B f r)
    (u : Core B) (t : Target B R a) : Expensive A (Remain B f) (f a) := by
  obtain ⟨j,hj,z⟩ := t.2
  have w := three_singles z
  have m (y) (e : R y) : Remain B f (f y) := ⟨y,(g.rich _ e).1,rfl⟩
  refine ⟨⟨m _ t.1,f j,m _ hj,joint_frame p z⟩,Nat.le_trans w (singles_frame p a),?_⟩
  intro D s h
  have cost := ((u.each _ (g.rich _ t.1).1).2 _ (sponsors_frame p s)).2
    (pure_of_separate (separate_frame p h))
  simpa only [List.length_map] using cost

end Ternary.Jay
