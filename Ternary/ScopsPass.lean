import Ternary.LittleaukMixed

/-! Pass the four-position restriction through light cuts with extra masks. -/
namespace Ternary.Scops
open Lower Chart
set_option maxHeartbeats 2820000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Littleauk
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
theorem inherits {I J : Type} {P : I → Prop} {Q : J → Prop}
    (w : Small P) {f : J → I} (a : ∀ i j, f i=f j → i=j) (g : ∀ j, Q j → P (f j)) :
    Small Q := by
  intro i j k l q x y z v t r
  have h : Quad (f i) (f j) (f k) (f l) :=
    ⟨fun e => q.ab (a _ _ e),fun e => q.ac (a _ _ e),fun e => q.ad (a _ _ e),
      fun e => q.bc (a _ _ e),fun e => q.bd (a _ _ e),fun e => q.cd (a _ _ e)⟩
  rcases w h (g i x) (g j y) (g k z) (g l v) _ (g t r) with e|e|e|e
  · exact .inl (a _ _ e)
  · exact .inr (.inl (a _ _ e))
  · exact .inr (.inr (.inl (a _ _ e)))
  exact .inr (.inr (.inr (a _ _ e)))

theorem retain {i : Fin (d+1)} (r : Child L i A) (w : Small (Rich L)) : Small (Rich A) :=
  inherits w (old_inj i) (fun _ e => rich_old r e)

def Goal (d : Nat) := ∀ A M : List (Box d),
    FlareCut.Balanced A → Fills A M → Small (Rich A) → Enough A M 0

theorem pay (ih : Goal d) (p : FlareCut.Balanced L) (h : Fills L U)
    (w : Small (Rich L)) (i : Fin (d+1)) (v : Fin 3) :
    Enough (singles L i) (singles U i) (pop L i v) := by
  have z := ih _ _ (LimeFree.evenSingles p i) (Umbra.glue p h i v) (retain (child_free L i) w)
  unfold Enough at *
  rw [List.length_append,LimeFree.hueSize] at z
  rw [pop_hue];omega

theorem lift_goal (ih : Goal d) : Goal (d+1) := by
  intro L U p h w
  by_cases b : ∃ i, Solo L i ∧ ∃ v, pop L i v≤3
  · obtain ⟨i,s,v,hv⟩ := b
    have y (j) : Enough (restrictList L i j) (restrictList U i j) 0 :=
      ih _ _ (LimeProfile.fixed p i j) (fun x => pay_fixed L U i j x (h _))
        (retain (child_fixed L i j) w)
    by_cases t : Tri L i
    · apply settle i y (pay ih p h w i v)
      have := reach_all t s
      have : live L ≤ 1 := by unfold live;split <;> decide
      omega
    obtain ⟨u,hu⟩ := no_hue t
    apply settle i y (pay ih p h w i u)
    have := reach_base L i
    omega
  have e : Rich L = Solo L := by
    funext i;apply propext
    exact ⟨fun t => t.1,
      fun s => ⟨s,fun v => Nat.le_of_not_gt (fun k => b ⟨i,s,v,by omega⟩)⟩⟩
  rw [e] at w
  exact Littleauk.at_most_four p h w

end Ternary.Scops
