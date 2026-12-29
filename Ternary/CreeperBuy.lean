import Ternary.MalkohaForest

/-! In the full-test induction, a three-box patch still gives strict surplus. -/
namespace Ternary.Creeper
open Lower Chart
set_option maxHeartbeats 3050000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Parrotbill Woodswallow
variable {j : Fin (d+1)} {u : Cut} {k n : Nat} {f : Fin n → Fin d}
open Malkoha
def Full (d : Nat) := ∀ A M : List (Box d), FlareCut.Balanced A →
  Fills A M → Admissible A (Core A 3) → Enough A M 0

theorem buy (ih : Full d) (p : FlareCut.Balanced L) (h : Fills L U)
    (w : Admissible L (Core L 3)) (t : Patch L j 3) :
    Enough (singles L j) (singles U j) 3 := by
  obtain ⟨Q,y,f⟩ := Woodswallow.glue p (fills_zero h) t
  have z := ih _ _ (LimeFree.evenSingles p j) f (kept (j:=j) (u:=none) w)
  unfold Enough at *
  rw [List.length_append] at z;omega

theorem step (ih : Full d) : Full (d+1) := by
  intro L U p h w
  by_cases b : ∃ i, Solo L i ∧ Patch L i 3
  · obtain ⟨i,s,t⟩ := b
    have y (v) : Enough (restrictList L i v) (restrictList U i v) 0 :=
      ih _ _ (LimeProfile.fixed p i v) (fun x => pay_fixed L U i v x (h _))
        (kept (j:=i) (u:=some v) w)
    by_cases e : Tri L i
    · apply settle i y (buy ih p h w t)
      have := reach_all e s
      have : live L≤1 := by unfold live;split <;> decide
      omega
    have f : Fills (singles L i) (singles U i) :=
      fun x => fresh p (each (fills_zero h) i) e x (.inl rfl)
    apply settle i y (ih _ _ (LimeFree.evenSingles p i) f (kept (j:=i) (u:=none) w))
    have := reach_base L i;omega
  have q : Admissible L (Core L 2) :=
    fun n a g r m z => w n a g r (fun i => ⟨(m i).1,fun t => b ⟨_,(m i).1,t⟩⟩) z
  exact (Weka.tree_iff.mp (Malkoha.tree p q)).1.plain U 0 (by decide) (fills_zero h)

end Ternary.Creeper
