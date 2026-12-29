import Ternary.RedstartProfit

/-! All active pressure directions of a zero leaf constrain its shifted prices. -/
namespace Ternary.Redstart
open Lower Chart
set_option maxHeartbeats 3260000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {n : Nat} {X Y : Path (Fin n)} {u : Cut} {i : Fin n} {f : Fin n → Fin d}
open Broadbill Fernbird Songlark
open Parrotbill Treepie
open Elepaio
theorem every (q : Region f A M) (s : Valid X) (w : X.length=n)
    (z : Songlark.toll f A M X=0) (e : (i,none)∈X)
    (h : Fires A (relabel f X) (f i)) (v : Fin 3) :
    2≤Songlark.toll f A M (Trogon.replaceStar X i v) := by
  have y := profit (i:=f i) (valid_relabel q.block.inj s) (guarded q s w)
    (external q) (shortage q s w z).2 (relabel_mem.mpr ⟨(i,none),e,rfl⟩) h v
  rw [Goawaybird.rename f q.block.inj,mass_relabel,mass_relabel,relabel_len] at y
  unfold Songlark.toll Songlark.weight
  have l : (Trogon.replaceStar X i v).length=X.length := by simp [Trogon.replaceStar]
  rw [l,show n-X.length=0 by omega,Nat.pow_zero]
  omega

theorem barred (q : Region f A M) (s : Valid X) (w : X.length=n)
    (z : Songlark.toll f A M X=0) (e : (i,none)∈X)
    {v : Fin 3} (a : Songlark.toll f A M (Trogon.replaceStar X i v)≤1)
    {x : Window d} (t : Along (relabel f X) x) : ¬Weka.Pressure A (f i) x := by
  intro b
  have := every q s w z e ⟨x,t,b⟩ v
  omega

theorem residue {y : Window d} (p : FlareCut.Balanced A)
    {Y : Path (Fin d)} (b : Signal A M Y y) : total A (vol y)%4=2 := by
  have := FlareCut.evenTotal p y
  have t := b.odd
  unfold CometCore.bit at t
  omega

end Ternary.Redstart
