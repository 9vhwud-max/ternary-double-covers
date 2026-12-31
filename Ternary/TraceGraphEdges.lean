import Ternary.TraceRankOriginal

/-! Joining owners by measured points after contracting the unsealed vertices. -/
namespace Ternary.TraceGraph
open Cycle Lift
set_option maxHeartbeats 10560000
set_option maxRecDepth 10566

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
open TraceDefect (value)
open TraceLabel (Allowed)
open TraceBasis (site)
variable {u : ι → Bool} {Y Z : List (Pt n)}
inductive Reach (w : ι → Pt n) (B : List (Pt n)) : ι → ι → Prop
  | loop (i : ι) : Reach w B i i
  | loose {i j : ι} : ¬Sealed w i → ¬Sealed w j → Reach w B i j
  | edge {i j : ι} {x : Pt n} : x∈B → Hit (w i) x → Hit (w j) x → Reach w B i j
  | rev {i j : ι} : Reach w B i j → Reach w B j i
  | join {i j k : ι} : Reach w B i j → Reach w B j k → Reach w B i k

def Flat (w : ι → Pt n) (B : List (Pt n)) (u : ι → Bool) :=
  ∀ {i j : ι}, Reach w B i j → u i=u j

theorem mono (t : ∀ x∈B, x∈D) (a : Reach w B i j) : Reach w D i j := by
  induction a with
  | loop i => exact .loop i
  | loose v b => exact .loose v b
  | edge h v b => exact .edge (t _ h) v b
  | rev _ ih => exact .rev ih
  | join _ _ p q => exact .join p q

end Ternary.TraceGraph
