import Ternary.GoldeneyeStar

/-! Qualify the actual price for either equality alternative using the parent tests. -/
namespace Ternary.Bullfinch
open Lower Chart
set_option maxHeartbeats 3140000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {n : Nat} {X Y : Path (Fin n)} {u : Cut} {i : Fin n} {f : Fin n → Fin d}
open Broadbill Fernbird Songlark
open Parrotbill
variable {g : Fin n → Fin (d+1)}
open Goldeneye
variable {B : List (Box d)} {e : Nat}
theorem branch (q : Region f A M) (r : Treecreeper.Vein A B) :
    Branch (Songlark.toll f A M) (Honeysucker.Marked f B) := by
  refine ⟨Honeysucker.start f r,?_,fun m a => Honeysucker.fork q.block.inj r m a,?_⟩
  · rintro X Y ⟨w,h,t⟩ b
    refine ⟨w,?_,t⟩
    intro y e
    obtain ⟨u,m,rfl⟩ := relabel_mem.mp e
    exact h _ (relabel_mem.mpr ⟨u,b m,rfl⟩)
  intro X m s b
  refine ⟨?_,Honeysucker.high q s b r m⟩
  rintro ⟨j,u⟩
  obtain ⟨w,z,t⟩ := m
  have := r.clear w ⟨f j,z _ (relabel_mem.mpr ⟨(j,none),u,rfl⟩)⟩
  omega

theorem paid (q : Region f A M) (a : ∀ i, Tri A (f i))
    (l : e≤1) (t : CheckAt A M e) (i : Fin n) (v : Fin 3) :
    2^(n-1)+1≤Songlark.toll f A M [(i,some v)]+e := by
  cases d with
  | zero => exact Fin.elim0 (f i)
  | succ d =>
    have y := Monal.plain_open q.below l t (f i) v
    have := Honeysucker.fixed_price q i v
    have := fixed_positive (a i) v
    unfold Enough live at y;split at y <;> omega

theorem full (q : Region f A M) (a : ∀ i, Tri A (f i)) (t : CheckAt A M 0) :
    Goldeneye.Full (Songlark.toll f A M) := by
  refine ⟨fun i v => paid q a (by decide : 0≤1) t i v,?_⟩
  intro X s b w
  have := Honeysucker.plain q s b w (by decide : 0≤1) t
  omega

end Ternary.Bullfinch
