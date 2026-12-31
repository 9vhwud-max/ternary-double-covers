import Ternary.TraceGateRotate

/-! Every triangle has zero sum, including nonlocal triangles. -/
namespace Ternary.TraceGate
open Cycle Lift
set_option maxHeartbeats 10240000
set_option maxRecDepth 10246

open TraceLine (Pt Hit Apart Even here there stay)
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
variable {F G : Pt n → Bool}
variable {w : ι → Pt n} {i j k l : ι}
open TraceBand (Thin Twice Inside)
open TracePath (link)
open TraceSeal (Tri Patch)
open TraceMove (Law Below)
theorem law (d : Thin w) (p : Even F) (s : Inside w F) (i j k : ι) :
    Law w F i j k := by
  suffices ∀ m, ∀ i j k, TraceSeal.size w i j k=m → Law w F i j k from
    this _ i j k rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro i j k y
    by_cases u : i=j
    · subst j; simp [Law]
    by_cases v : i=k
    · subst k; simp [Law,TracePath.swap d p s j i]
    by_cases z : j=k
    · subst k; simp [Law]
    subst m
    exact distinct d p s u v z (fun a b c h => ih _ h a b c rfl)

end Ternary.TraceGate
