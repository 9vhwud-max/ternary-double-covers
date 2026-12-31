import Ternary.TraceWeightsLabels

/-! Complete an arbitrary exterior scheme with precisely the root sites. -/
namespace Ternary.TraceWeights
open Cycle Lift
set_option maxHeartbeats 10430000
set_option maxRecDepth 10436

open TraceLine (Pt Hit Even here there)
open TraceList (Null Total Free Linear)
variable {n : Nat} {x y : Pt n} {a b : Fin 3} {t : Fin n}
variable {B D : List (Pt n)} {F : Pt n → Bool}
variable {ι : Type} {w : ι → Pt n} {i j k r : ι} {L C : List ι}
open TraceBand (Thin Twice Inside)
open TraceFace (color Sealed)
open TraceDefect (All)
open TraceEven (Anchor)
open TraceSpan (Reads Outside)
open TraceBasis (site keys)
theorem total (d : Thin w) (h : All L) (m : Anchor w r)
    (t : Reads w B) : Total Even (((keys w r L).map (site w r))++B) := by
  intro F p q
  have s := t F p fun x b => q x (List.mem_append.mpr (Or.inr b))
  apply zero d p s r
  exact labels d h m p s (fun x b => q x (List.mem_append.mpr (Or.inl b)))

theorem lower (d : Thin w) (h : All L) (m : Anchor w r)
    (t : Reads w B) : 2^n≤(keys w r L).length+B.length := by
  simpa only [List.length_append,List.length_map] using TraceSpan.large (total d h m t)

end Ternary.TraceWeights
