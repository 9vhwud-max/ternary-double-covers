import Ternary.SonglarkRelease

/-! After a cut at a mixed position there are at most three mixed positions left. -/
namespace Ternary.Littleauk
open Lower Chart
set_option maxHeartbeats 2810000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola Songlark
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {g : Fin 4 → Fin (d+1)} {i j k l : Fin 4}
def Small {I : Type} (P : I → Prop) :=
  ∀ ⦃i j k l⦄, Quad i j k l → P i → P j → P k → P l →
    ∀ t, P t → t=i ∨ t=j ∨ t=k ∨ t=l

theorem shrink_small {a : Fin (d+1)} (w : Small (Solo L)) (s : Solo L a)
    (r : Child L a A) : Series A := by
  refine ⟨fun _ => 0,fun _ _ _ _ _ => Nat.le_refl _,?_⟩
  intro i j k l x y z u _ _ _ b c e
  have q : Quad a (old a i) (old a j) (old a k) :=
    ⟨(old_ne _ _).symm,(old_ne _ _).symm,(old_ne _ _).symm,
      fun t => b (old_inj _ _ _ t),fun t => c (old_inj _ _ _ t),fun t => e (old_inj _ _ _ t)⟩
  have t := w q s (solo_old r x) (solo_old r y) (solo_old r z) _ (solo_old r u)
  rcases t with t|t|t|t
  · exact (old_ne _ _ t).elim
  · exact .inl (old_inj _ _ _ t)
  · exact .inr (.inl (old_inj _ _ _ t))
  exact .inr (.inr (old_inj _ _ _ t))

theorem four_points (q : Quad i j k l) (t : Fin 4) : t=i ∨ t=j ∨ t=k ∨ t=l := by
  have z : [i,j,k,l].Nodup := by
    simp [q.ab,q.ac,q.ad,q.bc,q.bd,q.cd]
  by_cases v : t∈[i,j,k,l]
  · simpa using v
  have := width (List.nodup_cons.mpr ⟨v,z⟩)
  exact False.elim (by change 5≤4 at this;omega)

theorem last_point (a : i≠j) (b : i≠k) (c : j≠k) : ∃ l, Quad i j k l := by
  have r : ∃ l : Fin 4, l∉[i,j,k] := by
    apply Classical.byContradiction;intro y
    have m : List.finRange 4 ⊆ [i,j,k] :=
      fun x _ => Classical.byContradiction (fun e => y ⟨x,e⟩)
    have t := (List.nodup_finRange _).length_le_of_subset m
    simp at t
  obtain ⟨l,h⟩ := r
  simp at h
  exact ⟨l,a,b,Ne.symm h.1,c,Ne.symm h.2.1,Ne.symm h.2.2⟩

theorem remaining (q : Model g L U) (v : Quad i j k l)
    (a : ¬Joint L (g i) (g j)) (b : ¬Joint L (g i) (g k)) :
    ∀ t, Joint L (g i) t → t=g l := by
  intro t h
  obtain ⟨z,rfl⟩ := q.covers t (joint_solo h)
  rcases four_points v z with rfl|rfl|rfl|rfl
  · exact (joint_ne h rfl).elim
  · exact (a h).elim
  · exact (b h).elim
  exact rfl

end Ternary.Littleauk
