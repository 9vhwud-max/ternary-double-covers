import Ternary.TwiteGap

/-! Root, single-star and letter identities for an actual closed block, with all splits. -/
namespace Ternary.Honeysucker
open Lower Chart
set_option maxHeartbeats 3120000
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
/-- The same offset relates every valid assignment to the actual survivor count. -/
theorem shift (q : Region f A M) (s : Valid X) :
    2^(d-X.length)+Songlark.toll f A M X =
    mass id A (relabel f X)+mass id M (relabel f X)+2^(n-X.length) := by
  rw [Parrotbill.cushion q s,mass_relabel,mass_relabel]
  rfl

theorem root (q : Region f A M) :
    2^d+Songlark.toll f A M []=A.length+M.length+2^n := by
  have t := shift q (X:=[]) (by simp [Valid])
  simpa only [List.length_nil,Nat.sub_zero,relabel,List.map_nil,mass_empty] using t

theorem regular (q : Region f A M) : Twite.Regular (Songlark.toll f A M) :=
  ⟨Parrotbill.rules q,Parrotbill.share q⟩

theorem one_mass (g : Fin n → Fin (d+1)) (L : List (Box (d+1))) (i : Fin n) (u : Cut) :
    mass id L (relabel g [(i,u)])=(takeCut L (g i) u).length := by
  change mass id L ((g i,u)::relabel (old (g i)) [])=_
  rw [mass_cut,mass_empty]

theorem one (q : Region g L U) (i : Fin n) (u : Cut) :
    2^d+Songlark.toll g L U [(i,u)] =
      (takeCut L (g i) u).length+(takeCut U (g i) u).length+2^(n-1) := by
  have t := shift q (X:=[(i,u)]) (by simp [Valid])
  rw [one_mass,one_mass] at t
  exact t

theorem free_price (q : Region g L U) (i : Fin n) :
    2^d+Songlark.toll g L U [(i,none)] =
      (singles L (g i)).length+(singles U (g i)).length+2^(n-1) :=
  one q i none

theorem fixed_price (q : Region g L U) (i : Fin n) (v : Fin 3) :
    2^d+Songlark.toll g L U [(i,some v)] =
      (restrictList L (g i) v).length+(restrictList U (g i) v).length+2^(n-1) :=
  one q i (some v)

end Ternary.Honeysucker
