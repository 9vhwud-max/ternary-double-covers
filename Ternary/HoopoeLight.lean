import Ternary.HoopoeNarrow

/-! Pay up to three actual pair occurrences at a light cut. -/
namespace Ternary.Hoopoe
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}

def Holds (d : Nat) :=
  ∀ A M : List (Box d), FlareCut.Balanced A → Fine A → Fills A M → Enough A M 0

theorem pay_light (ih : Holds d) (p : FlareCut.Balanced L) (q : Fine L)
    (h : Fills L U) (i : Fin (d+1)) (v : Fin 3) :
    Enough (singles L i) (singles U i) (pop L i v) := by
  have z := ih _ _ (LimeFree.evenSingles p i) (fine_child (child_free L i) q)
    (Umbra.glue p h i v)
  unfold Enough at *
  rw [List.length_append,LimeFree.hueSize] at z
  rw [pop_hue];omega

theorem no_hue {i : Fin (d+1)} (t : ¬Tri L i) : ∃ v, pop L i v=0 := by
  obtain ⟨v,a⟩ : ∃ v, ¬∃ b∈L, axis b i=.omitOne v := by
    apply Classical.byContradiction;intro e
    exact t (fun v => Classical.byContradiction fun k => e ⟨v,k⟩)
  refine ⟨v,?_⟩
  rw [pop_hue]
  apply Classical.byContradiction;intro h
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ (show hue L i v≠[] from
    fun e => h (by rw [e];rfl))
  exact a ⟨b,(List.mem_filter.mp hb).1,by simpa using (List.mem_filter.mp hb).2⟩

theorem raise (ih : Holds d) : Holds (d+1) := by
  intro L U p q h
  rcases narrow_or_light q with n|⟨i,s,v,hv⟩
  · exact narrow_floor p n h
  have y (j) : Enough (restrictList L i j) (restrictList U i j) 0 :=
    ih _ _ (LimeProfile.fixed p i j) (fine_child (child_fixed L i j) q)
      (fun x => pay_fixed L U i j x (h _))
  by_cases t : Tri L i
  · apply settle i y (pay_light ih p q h i v)
    have := reach_all t s
    have : live L ≤ 1 := by unfold live;split <;> decide
    omega
  obtain ⟨u,hu⟩ := no_hue t
  apply settle i y (pay_light ih p q h i u)
  have := reach_base L i
  omega

end Ternary.Hoopoe
