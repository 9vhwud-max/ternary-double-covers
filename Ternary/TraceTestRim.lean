import Ternary.TraceTestPatch

/-! Reading the three links on a single physical line. -/
namespace Ternary.TraceTest
open Cycle Lift
set_option maxHeartbeats 10220000
set_option maxRecDepth 10226

open TraceLine (Pt Hit Apart Even here there stay)
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
variable {F G : Pt n → Bool}
variable {w : ι → Pt n} {i j k l : ι}
open TraceBand (Thin Twice Inside)
open TracePath (link)
open TraceSeal (Tri Patch)
theorem avoid (v : Patch w i j k l t x) (z : a≠x t) :
    Hit (w l) (TraceLine.set x t a) := by
  intro o
  by_cases h : o=t
  · subst o; rw [here,top v]; exact z
  rw [there h]
  exact v.almost o h

theorem edge (d : Thin w) (p : Even F) (s : Inside w F) (u : i≠j)
    (v : Patch w i j k l t x) :
    (link w F i j ^^ link w F i l ^^ link w F j l)=false := by
  have ni : i≠l := by
    intro q
    exact v.left t ((top v).symm.trans (congrArg (fun z => w z t) q.symm))
  have nj : j≠l := by
    intro q
    exact v.right t ((top v).symm.trans (congrArg (fun z => w z t) q.symm))
  have e := TraceLine.every p x t (a:=x t) (b:=w j t) (c:=w i t)
    ⟨v.right t,v.left t,Ne.symm v.apart.1⟩
  rw [TraceLine.stay] at e
  rw [TracePath.read d p s u v.left v.right,
    TracePath.read d p s ni (TraceLine.turn v.left (Ne.symm v.apart.1))
      (avoid v (Ne.symm (v.right t))),
    TracePath.read d p s nj (TraceLine.turn v.right v.apart.1)
      (avoid v (Ne.symm (v.left t)))]
  exact e

end Ternary.TraceTest
