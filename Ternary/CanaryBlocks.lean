import Ternary.CanaryFull

/-! Rule out the seven labels with a bad 154-cut. -/
namespace Ternary.Canary
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Albatross (label labelled card1 card2 price Join bound totalOK rest)
open Spruce (Rib)
variable {p q x y z : Seat}
set_option maxHeartbeats 95000000

theorem stop0 : full (ext3 leaf0.p leaf0.q) (inc3 leaf0.p leaf0.q leaf0.r)=false :=
  by decide +kernel

theorem ban0 (h : Across leaf0.p leaf0.q leaf0.r) : False :=
  Bool.noConfusion ((h.z.full_ok (by decide +kernel)).symm.trans stop0)

theorem stop1 : full (ext3 leaf1.p leaf1.q) (inc3 leaf1.p leaf1.q leaf1.r)=false :=
  by decide +kernel

theorem ban1 (h : Across leaf1.p leaf1.q leaf1.r) : False :=
  Bool.noConfusion ((h.z.full_ok (by decide +kernel)).symm.trans stop1)

theorem stop2 : full (ext1 leaf2.p leaf2.q) (inc1 leaf2.p leaf2.q leaf2.r)=false :=
  by decide +kernel

theorem ban2 (h : Across leaf2.p leaf2.q leaf2.r) : False :=
  Bool.noConfusion ((h.v.full_ok (by decide +kernel)).symm.trans stop2)

theorem stop8 : full (ext1 leaf8.p leaf8.q) (inc1 leaf8.p leaf8.q leaf8.r)=false :=
  by decide +kernel

theorem ban8 (h : Across leaf8.p leaf8.q leaf8.r) : False :=
  Bool.noConfusion ((h.v.full_ok (by decide +kernel)).symm.trans stop8)

theorem stop9 : full (ext0 leaf9.p leaf9.q) (inc0 leaf9.p leaf9.q leaf9.r)=false :=
  by decide +kernel

theorem ban9 (h : Across leaf9.p leaf9.q leaf9.r) : False :=
  Bool.noConfusion ((h.u.full_ok (by decide +kernel)).symm.trans stop9)

theorem stop10 : full (ext0 leaf10.p leaf10.q) (inc0 leaf10.p leaf10.q leaf10.r)=false :=
  by decide +kernel

theorem ban10 (h : Across leaf10.p leaf10.q leaf10.r) : False :=
  Bool.noConfusion ((h.u.full_ok (by decide +kernel)).symm.trans stop10)

theorem stop11 : full (ext1 leaf11.p leaf11.q) (inc1 leaf11.p leaf11.q leaf11.r)=false :=
  by decide +kernel

theorem ban11 (h : Across leaf11.p leaf11.q leaf11.r) : False :=
  Bool.noConfusion ((h.v.full_ok (by decide +kernel)).symm.trans stop11)

end Ternary.Canary
