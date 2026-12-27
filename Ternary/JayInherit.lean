import Ternary.JayPurchase

/-! Cutting under absence of a resistant projection. -/
namespace Ternary.Jay
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def Absence (d : Nat) :=
  ∀ A M : List (Box d), FlareCut.Balanced A → ¬Projected A → Fills A M → Enough A M 0

theorem project_child (c : Child L i A) (z : ¬Projected L) : ¬Projected A := by
  rintro ⟨n,B,f,r,t,h⟩
  exact z ⟨n,B,_,_,link (child_frame c) t,h⟩

theorem child_pay (ih : Absence d) (z : ¬Projected L) (p : FlareCut.Balanced L)
    (h : Fills L U) (i : Fin (d+1)) (a : Fin 3) :
    Enough (restrictList L i a) (restrictList U i a) 0 :=
  ih _ _ (LimeProfile.fixed p i a) (project_child (child_fixed L i a) z)
    (fun x => pay_fixed L U i a x (h _))

theorem no_light (ih : Absence d) (p : FlareCut.Balanced L) (z : ¬Projected L)
    (h : Fills L U) (m : Solo L i) {v : Fin 3} (hv : pop L i v≤3) : Enough L U 0 := by
  have free (w) : Enough (singles L i) (singles U i) (pop L i w) := by
    have g := ih _ _ (LimeFree.evenSingles p i) (project_child (child_free L i) z)
      (Umbra.glue p h i w)
    unfold Enough at *
    rw [List.length_append,LimeFree.hueSize] at g
    rw [pop_hue];omega
  by_cases t : Tri L i
  · apply settle i (child_pay ih z p h i) (free v)
    have := reach_all t m
    have : live L≤1 := by unfold live;split <;> decide
    omega
  obtain ⟨a,ha⟩ := no_hue t
  apply settle i (child_pay ih z p h i) (free a)
  have := reach_base L i
  omega

end Ternary.Jay
