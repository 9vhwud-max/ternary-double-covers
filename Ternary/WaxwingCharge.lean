import Ternary.WaxwingOutside

/-! Correct the general free-axis price by the full parity saving. -/
namespace Ternary.Waxwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A B P : List (Box d)} {a b c : Box d}

open DawnMix CometInd HaloAxis HaloLiftAxis KiteCore SupportCode
open Active Active.Refine Active.Refine.Foot.Offset.Carrier
variable {L : List (Box (d+1))}

/-- The corrected charge applies to every even parent, before
making any geometric assumptions on a letter child. -/
theorem price_point (h : ∀ t, tally L t%2=0) (i : Fin (d+1)) (v : Fin 3) (x : Window d) :
    NovaCover.mark L (KiteFace.star i x) ≤ NovaCover.mark (singles L i) x+
      count (bucket L i (.omitOne v)) x%2 := by
  have q (s) : count (bucket L i s) x %2 = total (bucket L i s) (vol x) %2 := totalMod _ _
  have := q (.one v);have := q (.omitOne v)
  have := LimeFree.balance L i v x
  have := FlareCut.evenTotal h (extendAt x i (some v))
  have := NovaCover.singleCount L i v x
  unfold NovaCover.mark
  rw [NovaCover.freeCount]
  unfold bit
  rw [LimeFree.singleTrace]
  split <;> omega

theorem price (h : ∀ t, tally L t%2=0) (i : Fin (d+1)) (v : Fin 3) :
    NovaCover.free L i+rebate (bucket L i (.omitOne v))≤
      NovaCover.weight (singles L i)+2^d*(KiteFace.hue L i v).length := by
  have u (x : Window d) :
      NovaCover.mark L (KiteFace.star i x)+
        (count (bucket L i (.omitOne v)) x-count (bucket L i (.omitOne v)) x%2)≤
      NovaCover.mark (singles L i) x+count (bucket L i (.omitOne v)) x := by
    have := price_point h i v x;omega
  have w := census_mono 1 1 u
  rw [census_add,census_add,census_count,LimeFree.hueSize] at w
  exact w

end Ternary.Waxwing
