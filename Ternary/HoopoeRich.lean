import Ternary.HoopoeLinks

/-! Take inexpensive cuts before using any exemption. -/
namespace Ternary.Hoopoe
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}

variable {i : Fin (d+1)}

theorem solo_old (r : Child L i A) {j : Fin d} (s : Solo A j) : Solo L (old i j) := by
  obtain ⟨a,ha,v,e⟩ := s
  obtain ⟨b,hb,rfl⟩ := r.member a ha
  exact ⟨b,hb,v,by rw [←old_box];exact e⟩

theorem joint_old (r : Child L i A) {j k : Fin d} (s : Joint A j k) :
    Joint L (old i j) (old i k) := by
  intro v
  obtain ⟨a,ha,e,t,g⟩ := s v
  obtain ⟨b,hb,rfl⟩ := r.member a ha
  exact ⟨b,hb,by rw [←old_box];exact e,t,by rw [←old_box];exact g⟩

theorem thin_child (r : Child L i A) {j : Fin d} (h : Thin L (old i j)) : Thin A j :=
  fun k l a b => old_inj i k l (h _ _ (joint_old r a) (joint_old r b))

theorem narrow_child (r : Child L i A) (h : Narrow L) : Narrow A :=
  fun _ s => thin_child r (h _ (solo_old r s))

theorem rich_old (r : Child L i A) {j : Fin d} (s : Rich A j) : Rich L (old i j) :=
  ⟨solo_old r s.1,fun v => Nat.le_trans (s.2 v) (child_hit r j v)⟩

theorem fine_child (r : Child L i A) (h : Fine L) : Fine A :=
  fun _ j k a b c e f => old_inj i j k (h _ _ _ (rich_old r a)
    (rich_old r b) (rich_old r c) (joint_old r e) (joint_old r f))

theorem narrow_or_light (h : Fine A) :
    Narrow A ∨ ∃ i, Solo A i ∧ ∃ v, pop A i v ≤ 3 := by
  apply Classical.or_iff_not_imp_right.mpr
  intro he
  have g (i : Fin d) (s : Solo A i) : Rich A i :=
    ⟨s,fun v => Nat.le_of_not_gt (fun t => he ⟨i,s,v,by omega⟩)⟩
  intro i s j k a b
  exact h i j k (g i s) (g j (joint_solo a)) (g k (joint_solo b)) a b

end Ternary.Hoopoe
