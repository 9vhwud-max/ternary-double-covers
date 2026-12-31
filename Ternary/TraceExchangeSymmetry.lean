import Ternary.TraceExchangePrice

/-! Simultaneous contacts satisfy the stronger of the two directional counts. -/
namespace Ternary.TraceExchange
open Cycle Lift
set_option maxHeartbeats 10730000
set_option maxRecDepth 10736

open TraceLine (Pt Hit Even here there)
open TraceList (Null Total Free Linear)
variable {n : Nat} {x y : Pt n} {a b : Fin 3} {t : Fin n}
variable {B D : List (Pt n)} {F : Pt n → Bool}
variable {ι : Type} {w : ι → Pt n} {i j k r : ι} {L C : List ι}
open TraceBand (Thin Twice Inside)
open TraceFace (color Sealed)
open TraceDefect (All)
open TraceEven (Anchor)
open TraceCount (sealedList correction)
open TraceSlot (owners)
variable {κ : Type} {v : κ → Pt n} {M : List κ} {Y Z : List (Pt n)}
open TracePlane (row cost)
open TraceTwin (Joint)
open TraceOracle (refund)
theorem both (d : Thin w) (h : All L) (e : Thin v) (k : All M)
    (q : Joint w v Y) :
    max (need w L v M Y) (need v M w L Y)≤2*Y.length :=
  by
    have a := one d h e k q
    have b := one e k d h (TraceTwin.reverse q)
    omega

theorem plain (d : Thin w) (h : All L) (e : Thin v) (k : All M)
    (q : ∀ x, Twice w x → Twice v x → x∈Y) :
    (sealedList w L).length * units v M ≤ 2*Y.length := by
  have u := one d h e k (TraceTwin.all q)
  unfold need at u
  exact Nat.le_trans (Nat.le_add_right _ _) u

end Ternary.TraceExchange
