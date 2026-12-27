import Ternary.HawfinchRepair

/-! A protected direction must relay to an expensive projection. -/
namespace Ternary.Hawfinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

theorem spare_step (ih : Leveling d) (p : FlareCut.Balanced L)
    (s : ¬Obstruction L (Solo L)) (t : ¬Heavy L i) (h : Spare L U i) :
    Enough L U 2 := by
  have v (u) := ih.basic _ _ (LimeProfile.fixed p i u)
    (mixed_child (child_fixed L i u) s) 1 (by decide) (fixed_spare h u)
  have g : SomeStar L U i := some_spare h
  by_cases j : ∃ k, Joint L i k
  · obtain ⟨k,hk⟩ := j
    have tr : Tri L i := fun a => by
      obtain ⟨b,hb,he,_⟩ := hk a
      exact ⟨b,hb,he⟩
    have c (a : Fin 3) : Enough (singles L i) (singles U i) (pop L i a+1) :=
      price ih p s (by decide : 1≤1)
        (fun x e => g x (e.resolve_left (by decide))) a
    have l : live L≤1 := by unfold live;split <;> decide
    by_cases m : Solo L i
    · obtain ⟨a,ha⟩ : ∃ a, pop L i a≤3 := by
        apply Classical.byContradiction
        intro hn
        have hz (a) : 4≤pop L i a := by
          have : ¬pop L i a≤3 := fun e => hn ⟨a,e⟩
          omega
        exact t ⟨⟨k,hk⟩,fun a => Nat.le_trans (by decide) (hz a),fun _ => ⟨m,hz⟩⟩
      apply settle i v (c a)
      have := reach_all tr m
      omega
    obtain ⟨a,ha⟩ : ∃ a, pop L i a≤2 := by
      apply Classical.byContradiction
      intro hn
      have hz (a) : 3≤pop L i a := by
        have : ¬pop L i a≤2 := fun e => hn ⟨a,e⟩
        omega
      exact t ⟨⟨k,hk⟩,hz,fun g => False.elim (m g)⟩
    apply settle i v (c a)
    have := reach_tri tr
    omega
  apply settle i v (no_joint ih p s g j)
  have := reach_base L i
  omega

theorem cut_relay (ih : Leveling d) (p : FlareCut.Balanced L)
    (s : ¬Obstruction L (Solo L)) (a : SomeStar L U i)
    (b : ¬Broad L i) (r : ¬Relay L i) :
    Enough (singles L i) (singles U i) 2 := by
  by_cases hj : ∃ k, Joint L i k
  · obtain ⟨k,hk⟩ := hj
    obtain ⟨j,rfl⟩ := old_onto i k (Ne.symm (joint_ne hk))
    have nh : ¬Heavy (singles L i) j := fun he => r ⟨j,hk,he⟩
    have t : Thin L i := fun x y g f => Classical.byContradiction
      (fun e => b ⟨x,y,e,g,f⟩)
    exact ih.spare _ _ (LimeFree.evenSingles p i)
      (mixed_child (child_free L i) s) j nh (double_spare p a t hk)
  have := no_joint ih p s a hj
  unfold Enough at *
  omega

end Ternary.Hawfinch
