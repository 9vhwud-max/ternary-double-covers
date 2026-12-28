import Ternary.LittleaukSpare

/-! Choose a low-cost free cut and pay its bill with three letter children. -/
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
theorem low_exit (q : Model g L U) (w : Small (Solo L)) (s : Solo L (g i)) (e : i≠j)
    (b : ∀ t, Joint L (g i) t → t=g j) :
    2^d≤(singles L (g i)).length+(singles U (g i)).length+2 := by
  cases d with
  | zero => have := Songlark.fits q;omega
  | succ d =>
    have f : g j≠g i := fun z => e (q.inj _ _ z.symm)
    obtain ⟨a,r⟩ := old_onto _ _ f
    have y := shrink_small w s (child_free L (g i))
    have t := thin_expense q y e r (sole_spare q b r)
    have z := toll_one q i none
    simp only [takeCut] at z
    omega

theorem some_star (q : Model g L U) (w : Small (Solo L)) (s : ∀ i, Solo L (g i)) :
    ∃ i, 2^d≤(singles L (g i)).length+(singles U (g i)).length+2 := by
  by_cases b : TwoTargets g L
  · exact Songlark.release q b
  apply Classical.byContradiction;intro no
  apply b
  intro i j k a c e
  obtain ⟨l,v⟩ := last_point a c e
  apply Classical.byContradiction;intro r
  have u := remaining q v (fun t => r (.inl t)) (fun t => r (.inr t))
  exact no ⟨i,low_exit q w (s i) v.ad u⟩

theorem settle_star (p : FlareCut.Balanced L) (h : Fills L U) (w : Small (Solo L))
    {a : Fin (d+1)} (s : Solo L a)
    (b : 2^d≤(singles L a).length+(singles U a).length+2) :
    Enough L U 0 := by
  have y (u : Fin 3) : Enough (restrictList L a u) (restrictList U a u) 0 :=
    (stages d).plain _ _ (LimeProfile.fixed p a u) (shrink_small w s (child_fixed _ _ _))
      0 (by decide) (fixed_check (fills_zero h) a u)
  by_cases r : Tri L a
  · have z : Enough (singles L a) (singles U a) 3 := by
      have : live (singles L a)≤1 := by unfold live;split <;> decide
      unfold Enough;omega
    apply settle a y z
    have := reach_all r s
    have : live L≤1 := by unfold live;split <;> decide
    omega
  have z := (stages d).plain _ _ (LimeFree.evenSingles p a)
    (shrink_small w s (child_free _ _)) 0 (by decide) (fresh p (each (fills_zero h) a) r)
  apply settle a y z
  have := reach_base L a;omega

end Ternary.Littleauk
