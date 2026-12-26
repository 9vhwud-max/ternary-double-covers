import Ternary.KittiwakePeel

/-! Stripping a nonrich coordinate can only restrict the remaining sources. -/
namespace Ternary.Kittiwake
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}


def Permits (A M : List (Box d)) := Peel A M (Rich A) ∨ ∃ f, OrderOK A M (Rich A) f

theorem permits_down {i : Fin (d+1)} (r : Pull L U i A M) (c : Child L i A)
    (g : Permits L U) : Permits A M := by
  rcases g with h|⟨f,h⟩
  · exact Or.inl (peel_down h r (fun _ a => rich_old c a))
  exact Or.inr ⟨_,order_down h r (fun _ a => rich_old c a)⟩

theorem ready_or_light (p : FlareCut.Balanced A) (g : Permits A M) :
    Tree A M [] ∨ ∃ i, Solo A i ∧ ∃ v, pop A i v ≤ 3 := by
  apply Classical.or_iff_not_imp_right.mpr
  intro b
  have e : Rich A = Solo A := by
    funext i;apply propext
    exact ⟨fun t => t.1,
      fun s => ⟨s,fun v => Nat.le_of_not_gt (fun k => b ⟨i,s,v,by omega⟩)⟩⟩
  unfold Permits at g
  rw [e] at g
  rcases g with t|⟨f,t⟩
  · exact peel_tree p t
  exact start p t

def Rate (d : Nat) :=
  ∀ A M : List (Box d), FlareCut.Balanced A → Permits A M → Fills A M → Enough A M 0

theorem buy (ih : Rate d) (p : FlareCut.Balanced L) (g : Permits L U)
    (h : Fills L U) (i : Fin (d+1)) (v : Fin 3) :
    Enough (singles L i) (singles U i) (pop L i v) := by
  have r := permits_down (pull_extra L U i (KiteCore.bucket L i (.omitOne v))) (child_free L i) g
  have z := ih _ _ (LimeFree.evenSingles p i) r (Umbra.glue p h i v)
  unfold Enough at *
  rw [List.length_append,LimeFree.hueSize] at z
  rw [pop_hue];omega

theorem step (ih : Rate d) : Rate (d+1) := by
  intro L U p g h
  rcases ready_or_light p g with n|⟨i,s,v,hv⟩
  · exact certified p h n
  have y (j) : Enough (restrictList L i j) (restrictList U i j) 0 :=
    ih _ _ (LimeProfile.fixed p i j)
      (permits_down (pull_letter L U i j) (child_fixed L i j) g)
      (fun x => pay_fixed L U i j x (h _))
  by_cases t : Tri L i
  · apply settle i y (buy ih p g h i v)
    have := reach_all t s
    have : live L ≤ 1 := by unfold live;split <;> decide
    omega
  obtain ⟨u,hu⟩ := no_hue t
  apply settle i y (buy ih p g h i u)
  have := reach_base L i
  omega

end Ternary.Kittiwake
