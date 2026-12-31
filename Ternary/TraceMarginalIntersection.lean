import Ternary.TraceExchangeSymmetry

/-! Two unrelated exact covers on the same ternary coordinates. -/
namespace Ternary.TraceMarginal
open Cycle Lift
set_option maxHeartbeats 10740000
set_option maxRecDepth 10746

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
open TraceExchange (units)
open TraceSlot (family)
open TracePoint (point)
open TraceVolume (Measures)
variable {P R : List (Box n)}
theorem demand {q : Nat} (h : All L) (g : Double (family w L++R)) (a : Measures R q) :
    (sealedList w L).length=2^n-q+correction w L ∧ units w L=2^n-q := by
  obtain ⟨r,u,v⟩ := TraceVolume.exactCost h g
  have e := TraceVolume.unique a u
  have t : q≤2^n := by
    obtain ⟨B,_,f,_,rfl⟩ := a.1
    exact TraceSpan.small f
  unfold units
  omega

theorem cross (h : All L) (k : All M)
    (g : Double (family w L++R)) (f : Double (family v M++P))
    {q z : Nat} (a : Measures R q) (b : Measures P z)
    (t : ∀ x, tally R (point x)=0 → tally P (point x)=0 → x∈Y) :
    (2^n-q+correction w L)*(2^n-z)≤2*Y.length := by
  rw [←(demand h g a).1,←(demand k f b).2]
  exact TraceExchange.plain (TraceBind.thin h g) h (TraceBind.thin k f) k
    (fun x u e => t x ((TraceBind.covered h g).mp u) ((TraceBind.covered k f).mp e))

end Ternary.TraceMarginal
