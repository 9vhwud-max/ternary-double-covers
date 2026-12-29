import Ternary.ElepaioSignal

/-! Every two starred zeros of the actual closed-block price have simultaneous witnesses. -/
namespace Ternary.Elepaio
open Lower Chart
set_option maxHeartbeats 3250000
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
theorem shortage (q : Region f A M) (s : Valid X) (w : X.length=n)
    (z : Songlark.toll f A M X=0) :
    Short M (relabel f X) ∧ mass id A (relabel f X)=0 := by
  apply critical (valid_relabel q.block.inj s) (guarded q s w) (external q)
  have e := Honeysucker.shift q s
  rw [z,show n-X.length=0 by omega,Nat.pow_zero] at e
  rw [relabel_len]
  omega

theorem align (s : Valid X) (w : X.length=n) (t : Valid Y) (r : Y.length=n)
    (f : Fin n → Fin d) : Aligned (relabel f X) (relabel f Y) :=
  fun k => (Fishowl.complete_free s w f k).trans (Fishowl.complete_free t r f k).symm

theorem double_zero (q : Region f A M) (s : Valid X) (w : X.length=n)
    (h : Trogon.Starred X) (z : Songlark.toll f A M X=0)
    (t : Valid Y) (r : Y.length=n) (b : Trogon.Starred Y) (c : Songlark.toll f A M Y=0) :
    ∃ x y, Signal A M (relabel f X) x ∧ Signal A M (relabel f Y) y ∧
      Coincide (relabel f X) x y := by
  obtain ⟨p,u⟩ := shortage q s w z
  obtain ⟨l,v⟩ := shortage q t r c
  exact paired (align s w t r f) p u (agrees q h) l v (agrees q b)

theorem island {e : Nat} {L : List (Box e)} {g : Fin d → Fin e}
    (k : Ptarmigan.Island L A M g f)
    (s : Valid X) (w : X.length=n) (h : Trogon.Starred X) (z : Songlark.toll f A M X=0)
    (t : Valid Y) (r : Y.length=n) (b : Trogon.Starred Y) (c : Songlark.toll f A M Y=0) :
    ∃ x y, Signal A M (relabel f X) x ∧ Signal A M (relabel f Y) y ∧
      Coincide (relabel f X) x y :=
  double_zero (Bullfinch.simultaneous k.witness.bad k.shut k.mixed).1 s w h z t r b c

end Ternary.Elepaio
