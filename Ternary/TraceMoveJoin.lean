import Ternary.TraceTestRim

/-! Gluing three binary triangle equations. -/
namespace Ternary.TraceMove
open Cycle Lift
set_option maxHeartbeats 10230000
set_option maxRecDepth 10236

open TraceLine (Pt Hit Apart Even here there stay)
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
variable {F G : Pt n → Bool}
variable {w : ι → Pt n} {i j k l : ι}
open TraceBand (Thin Twice Inside)
open TracePath (link)
open TraceSeal (Tri Patch)
def Law (w : ι → Pt n) (F : Pt n → Bool) (i j k : ι) :=
  (link w F i j ^^ link w F i k ^^ link w F j k)=false

theorem back (d : Thin w) (p : Even F) (s : Inside w F)
    (e : Law w F j k i) : Law w F i j k := by
  unfold Law at *
  rw [TracePath.swap d p s j i,TracePath.swap d p s k i] at e
  exact (show ∀ a b c : Bool, (c ^^ a ^^ b)=false → (a ^^ b ^^ c)=false by decide) _ _ _ e

theorem join (u : Law w F i j l) (v : Law w F i k l) (z : Law w F j k l) :
    Law w F i j k := by
  unfold Law at *
  exact (show ∀ a b c d e f : Bool, (a ^^ d ^^ e)=false →
    (b ^^ d ^^ f)=false → (c ^^ e ^^ f)=false → (a ^^ b ^^ c)=false by decide)
    _ _ _ _ _ _ u v z

end Ternary.TraceMove
