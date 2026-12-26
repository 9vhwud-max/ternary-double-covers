import Ternary.JackdawRelay

/-! Two tricoloured directions with no external target suffice. -/
namespace Ternary.Jackdaw
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}

theorem paired (ih : Stage d) (p : FlareCut.Balanced L) (s : Series L)
    (i j : Fin (d+1)) (ne : i≠j) (r : Back L i j) (t : Back L j i)
    (a : Tri L i) (b : Tri L j) (h : Outside L U i j) :
    2^(d+1) ≤ L.length+U.length+1 := by
  obtain ⟨k,rfl⟩ := old_onto i j (Ne.symm ne)
  have v (x) := ih.stop _ _ (LimeProfile.fixed p i x)
    (descend_series (child_fixed L i x) s) k
    (stop_child (child_fixed L i x) t) (outer_fixed h x)
  have z := ih.stop _ _ (LimeFree.evenSingles p i)
    (descend_series (child_free L i) s) k
    (stop_child (child_free L i) t) (outer_free p r h)
  obtain ⟨c,hc,e⟩ := special a (tri_varies b)
  have f := free_price z hc
  have y := letter_price v a e
  have := y 0;have := y 1;have := y 2
  have w := NovaCover.lengths L i
  have m := NovaCover.lengths U i
  simp only [sum3] at w m
  unfold DawnMix.size tri at f
  rw [Nat.pow_succ]
  omega

/-- A reverse joint arrow puts all three pair colours in the
actual singleton projection. -/
theorem reverse_tri {i : Fin (d+1)} {j : Fin d}
    (r : Joint L (old i j) i) : Tri (singles L i) j := by
  intro v
  obtain ⟨b,hb,e,t,g⟩ := r v
  exact ⟨shrink b i,free_mem hb g,by rw [old_box];exact e⟩

end Ternary.Jackdaw
