import Ternary.JackdawScope

/-! The lowest occupied rank and the light-coordinate alternative. -/
namespace Ternary.Jackdaw
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}

theorem least (P : Fin d → Prop) (f : Fin d → Nat) (h : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, P j → f i≤f j := by
  obtain ⟨a,ha⟩ := h
  suffices ∀ n, ∀ k, P k → f k=n → ∃ i, P i ∧ ∀ j, P j → f i≤f j from
    this _ a ha rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k hk ek
    by_cases z : ∃ j, P j ∧ f j<n
    · obtain ⟨j,p,u⟩ := z
      exact ih _ u j p rfl
    exact ⟨k,hk,fun j p => Nat.le_of_not_gt (fun e => z ⟨j,p,by omega⟩)⟩

theorem basin (s : Series A) (h : ∃ i, Solo A i) : ∃ R, Basin A R := by
  obtain ⟨f,c⟩ := s
  obtain ⟨i,p,l⟩ := least _ f h
  refine ⟨fun j => Solo A j ∧ f j=f i,⟨i,p,rfl⟩,fun _ t => t.1,?_,?_⟩
  · rintro a b ⟨u,v⟩ g
    have t := joint_solo g
    exact ⟨t,Nat.le_antisymm (v ▸ c.down _ _ u t g) (l b t)⟩
  rintro a b k e ⟨ha,x⟩ ⟨hb,y⟩ ⟨hk,z⟩ ⟨he,w⟩
  exact c.triple _ _ _ _ ha hb hk he (y.trans x.symm) (z.trans x.symm) (w.trans x.symm)

theorem series_or_light (s : Ranked A) :
    Series A ∨ ∃ i, Solo A i ∧ ∃ v, pop A i v ≤ 3 := by
  apply Classical.or_iff_not_imp_right.mpr
  intro he
  have g (i : Fin d) (t : Solo A i) : Rich A i :=
    ⟨t,fun v => Nat.le_of_not_gt (fun z => he ⟨i,t,v,by omega⟩)⟩
  obtain ⟨f,z⟩ := s
  exact ⟨f,fun a b x y => z.down a b (g a x) (g b y),
    fun a b c e x y u v => z.triple a b c e (g a x) (g b y) (g c u) (g e v)⟩

end Ternary.Jackdaw
