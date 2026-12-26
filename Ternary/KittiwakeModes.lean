import Ternary.KittiwakeWide

/-! Five distinct projections needed for every source in one common core. -/
namespace Ternary.Kittiwake
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}


def agrees (S : Fin d → Prop) (x y : Window d) := ∀ j, S j → axis x j=axis y j

def twin (x y : Window d) : Ticket d := fun j t => t=axis x j ∨ t=axis y j

theorem fits_twin {x y w : Window d} {S : Fin d → Prop} (e : agrees S w x ∨ agrees S w y) :
    fitsOn S (twin x y) w := by
  intro j t
  exact e.imp (fun h => h j t) (fun h => h j t)

/-- No four arbitrary words, even allowing repetition, cover all
source projections onto the common obstruction. -/
theorem not_four {i : Fin d} {S : Fin d → Prop} (o : Obstructs A M S) (h : S i)
    (a b c e : Window d) :
    ∃ x, Source A M i x ∧ ¬agrees S x a ∧ ¬agrees S x b ∧ ¬agrees S x c ∧ ¬agrees S x e := by
  apply Classical.byContradiction;intro no
  apply o.2.2 i h
  refine ⟨twin a b,twin c e,fun _ _ => ⟨binary_width _ _,binary_width _ _⟩,?_⟩
  intro x w
  by_cases q : agrees S x a ∨ agrees S x b
  · exact .inl (fits_twin q)
  exact .inr (fits_twin (Classical.or_iff_not_imp_left.mpr (fun m =>
    Classical.byContradiction (fun n => no ⟨x,w,fun h => q (.inl h),fun h => q (.inr h),m,n⟩))))

theorem mixed_obstruction (h : Mixed A M) (b : A.length+M.length < 2^d+live A) :
    ∃ S, Obstructs A M S :=
  obstruction (fun r => Nat.not_le_of_lt b (mixed h r))

theorem simple_order {f : Fin d → Nat} (h : Double A)
    (q : ∀ i j, Before (Rich A) f i j → width (display A [] i j) ≤ 2) :
    2^d < A.length :=
  strict h (.inr ⟨f,fun i j b => Nat.le_trans (q _ _ b) (by decide),
    fun _ k j _ b _ _ _ => q k j b⟩)

end Ternary.Kittiwake
