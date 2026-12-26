import Ternary.HoopoeProtect

/-! Simultaneous proof of the three levels of testing. -/
namespace Ternary.Hoopoe
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}

theorem settle_basic (ih : Level d) (p : FlareCut.Balanced L) (n : Narrow L)
    {e : Nat} (he : e≤1) (h : CheckAt L U e) : Enough L U e := by
  obtain ⟨i,b⟩ := chosen L
  have v (j) := ih.basic _ _ (LimeProfile.fixed p i j)
    (narrow_child (child_fixed L i j) n) e he (fixed_check h i j)
  have a := each h i
  have c : SomeStar L U i := fun x _ => a x
  have l : live L ≤ 1 := by unfold live;split <;> decide
  by_cases t : Tri L i
  · rcases b with s|s
    · apply settle i v (protect ih p n c (n i s))
      have := reach_all t s
      omega
    apply settle i v (soft ih p n c (fun j hj => s _ (joint_solo hj)))
    have := reach_tri t
    omega
  have z := ih.basic _ _ (LimeFree.evenSingles p i)
    (narrow_child (child_free L i) n) 0 (by decide) (fresh p a t)
  apply settle i v z
  have := reach_base L i
  omega

theorem all_levels (d : Nat) : Level d := by
  induction d with
  | zero => exact at_zero
  | succ d ih =>
    exact ⟨fun _ _ p n _ e h => settle_basic ih p n e h,
      fun _ _ p n _ t h => settle_spare ih p n t h⟩

/-- Both a restricted and an unrestricted assertion for the weak filling test. -/
theorem narrow_floor (p : FlareCut.Balanced A) (n : Narrow A) (h : Fills A M) :
    2^d+live A ≤ A.length+M.length :=
  (all_levels d).basic A M p n 0 (by decide) (fills_zero h)

theorem all_pairs (p : FlareCut.Balanced A)
    (a : ∀ i, ∀ b∈A, ∃ v, axis b i=.omitOne v) (h : Fills A M) :
    2^d+live A ≤ A.length+M.length := by
  apply narrow_floor p _ h
  rintro i ⟨b,hb,v,hv⟩
  obtain ⟨t,e⟩ := a i b hb
  rw [hv] at e;contradiction

end Ternary.Hoopoe
