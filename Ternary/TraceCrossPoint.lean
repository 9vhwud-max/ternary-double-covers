import Ternary.TraceCrossChoice

/-! An intersection chosen relative to a third word. -/
namespace Ternary.TraceCross
open Cycle Lift
set_option maxHeartbeats 10160000
set_option maxRecDepth 10166

open TraceLine (Pt Hit Apart Even here there stay)
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
variable {F G : Pt n → Bool}
def joint (p q r : Pt n) : Pt n := fun i => pick (p i) (q i) (r i)

theorem left (p q r : Pt n) : Hit p (joint p q r) := fun _ => (first _ _ _).1

theorem right (p q r : Pt n) : Hit q (joint p q r) := fun _ => (first _ _ _).2

theorem endAt (p q r : Pt n) (t : Fin n) :
    joint p q r t=r t ↔ Apart (p t) (q t) (r t) := across _ _ _

theorem noThird {s : Fin 3} (u : s≠a) (v : s≠b) (w : s≠c) :
    ¬Apart a b c := fun h => w (exclude h u v)

end Ternary.TraceCross
