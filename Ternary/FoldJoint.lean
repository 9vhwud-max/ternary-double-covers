import Ternary.FoldBitsShape
import Ternary.FoldBitsEx
import Ternary.FoldPool
import Ternary.FoldReduce

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

variable {f : Fin 5 → Fin d} {r s : Fin 5} {y : Window d} {u : Box d}
  {a : Fin 6} {M : Fin 5 → Fin 5}
variable {v : Fin 5 → Fin 3} {e : Box d}

theorem exactSix (h : Peak L x b c) (w : Wheel L x b f)
    (no : ∀ r, ¬Spans L x b c (rot f r)) (sz : (secondaries L x b c f).length = 6) :
    let D := secondaries L x b c f
    let p := colour5 x b c f
    Span.Profiles (Span.cnt D p 4) (Span.cnt D p 6) (Span.cnt D p 8) :=
  (jointOdd h w no).classify sz

theorem allFour (h : Peak L x b c) (w : Wheel L x b f)
    {P : Fin 5 → Nat} (pay : ∀ r, Rim.Claim L x b c (rot f r) (P r))
    {D E : List (Window d)} (nd : D.Nodup) (z : ∀ y ∈ D, Purse.Hit L x y)
    (ne : E.Nodup) (q : ∀ y ∈ E, 4 ≤ count L y ∧ Purse.Quad L x y) :
    Purse.tariff2345 L 1 30 12 36 x ≤
      480 - (8*D.length + 30*sumI P + 12*E.length + 36*(spans L x b c f - 3)) := by
  have := Purse.fold_use h nd z
  have := Purse.four_list h ne q
  have := Purse.base_boost L x
  have := Rim.sumPaid h w pay
  have := flex22 h w
  omega

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
