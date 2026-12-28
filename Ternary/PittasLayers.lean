import Ternary.PittasMatch

/-! Use the assigned cells in the twelve letter layers with the correct cyclic orientations. -/
namespace Ternary.Pittas
open Lower Chart
set_option maxHeartbeats 2970000
set_option maxRecDepth 4096

open Poliolimnas Greylag
open Bluebill
open Koel
open Leafbird
open Stonechat
open Antwren
variable {p : Table} {m : Shares}

theorem layerA (h : Bounds p) (r : Trogon.High p) (d : Matched p m) (u : Ltr) :
    Balance (setA p u) (sq m.BA) (sq m.CA) (sq m.DA) := by
  refine balance (properA h r u)
    (u:=(fun v => m.DC u v)) (v:=(fun v => m.CD u v))
    (w:=(fun v => m.BD u v)) (x:=(fun v => m.DB u v))
    (y:=(fun v => m.CB u v)) (z:=(fun v => m.BC u v)) ?_
  exact ⟨fun v => reversed d.vCD u v,
    fun v => d.vBD.assigned u v,
    fun v => reversed d.vBC u v,
    ⟨fun x y => d.vBD.left y u x,
      fun x y => d.vBC.left x u y, other_shared (k:=u) d.vAB⟩,
    ⟨fun x y => d.vCD.left y u x,
      fun x y => d.vBC.right x u y, other_shared (k:=u) d.vAC⟩,
    ⟨fun x y => d.vCD.right y u x,
      fun x y => d.vBD.right x u y, other_shared (k:=u) d.vAD⟩⟩

theorem layerB (h : Bounds p) (r : Trogon.High p) (d : Matched p m) (u : Ltr) :
    Balance (setB p u) (sq m.AB) (sq m.CB) (sq m.DB) := by
  refine balance (properB h r u)
    (u:=(fun v => m.DC v u)) (v:=(fun v => m.CD v u))
    (w:=(fun v => m.AD u v)) (x:=(fun v => m.DA u v))
    (y:=(fun v => m.CA u v)) (z:=(fun v => m.AC u v)) ?_
  exact ⟨fun v => reversed d.vCD v u,
    fun v => d.vAD.assigned u v,
    fun v => reversed d.vAC u v,
    ⟨fun x y => d.vAD.left y u x,
      fun x y => d.vAC.left x u y, shared (k:=u) d.vAB⟩,
    ⟨fun x y => d.vCD.left y x u,
      fun x y => d.vAC.right x u y, other_shared (k:=u) d.vBC⟩,
    ⟨fun x y => d.vCD.right y x u,
      fun x y => d.vAD.right x u y, other_shared (k:=u) d.vBD⟩⟩

theorem layerC (h : Bounds p) (r : Trogon.High p) (d : Matched p m) (u : Ltr) :
    Balance (setC p u) (sq m.AC) (sq m.BC) (sq m.DC) := by
  refine balance (properC h r u)
    (u:=(fun v => m.DB v u)) (v:=(fun v => m.BD v u))
    (w:=(fun v => m.AD v u)) (x:=(fun v => m.DA v u))
    (y:=(fun v => m.BA u v)) (z:=(fun v => m.AB u v)) ?_
  exact ⟨fun v => reversed d.vBD v u,
    fun v => d.vAD.assigned v u,
    fun v => reversed d.vAB u v,
    ⟨fun x y => d.vAD.left y x u,
      fun x y => d.vAB.left x u y, shared (k:=u) d.vAC⟩,
    ⟨fun x y => d.vBD.left y x u,
      fun x y => d.vAB.right x u y, shared (k:=u) d.vBC⟩,
    ⟨fun x y => d.vBD.right y x u,
      fun x y => d.vAD.right x y u, other_shared (k:=u) d.vCD⟩⟩

theorem layerD (h : Bounds p) (r : Trogon.High p) (d : Matched p m) (u : Ltr) :
    Balance (setD p u) (sq m.AD) (sq m.BD) (sq m.CD) := by
  refine balance (properD h r u)
    (u:=(fun v => m.CB v u)) (v:=(fun v => m.BC v u))
    (w:=(fun v => m.AC v u)) (x:=(fun v => m.CA v u))
    (y:=(fun v => m.BA v u)) (z:=(fun v => m.AB v u)) ?_
  exact ⟨fun v => reversed d.vBC v u,
    fun v => d.vAC.assigned v u,
    fun v => reversed d.vAB v u,
    ⟨fun x y => d.vAC.left y x u,
      fun x y => d.vAB.left x y u, shared (k:=u) d.vAD⟩,
    ⟨fun x y => d.vBC.left y x u,
      fun x y => d.vAB.right x y u, shared (k:=u) d.vBD⟩,
    ⟨fun x y => d.vBC.right y x u,
      fun x y => d.vAC.right x y u, shared (k:=u) d.vCD⟩⟩

end Ternary.Pittas
