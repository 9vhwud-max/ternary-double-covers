import Ternary.PittasLayers

/-! The row, column and transverse conditions use the very same twelve indicator matrices. -/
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
variable {p : Table}

theorem register (h : Bounds p) (r : Trogon.High p) : ∃ m, Ledger p m := by
  obtain ⟨m,d⟩ := distribute r
  exact ⟨m,
    ⟨layerA h r d,Trogon.step _ (h.uCD.base.vertical none)⟩,
    ⟨layerB h r d,Trogon.step _ (h.uCD.base.horizontal none)⟩,
    ⟨layerC h r d,Trogon.step _ (h.uAB.base.vertical none)⟩,
    ⟨layerD h r d,Trogon.step _ (h.uAB.base.horizontal none)⟩,
    statement h.uAB h.uBA d.vAB,
    statement h.uAC h.uCA d.vAC,
    statement h.uAD h.uDA d.vAD,
    statement h.uBC h.uCB d.vBC,
    statement h.uBD h.uDB d.vBD,
    statement h.uCD h.uDC d.vCD⟩

theorem impossible (h : Bounds p) (r : Trogon.High p)
    (e : 0<p none none none none ∨ ∀ u, 2≤p none none none (some u)) : False := by
  obtain ⟨_,d⟩ := register h r
  exact e.elim (positive d) (pointed d)

end Ternary.Pittas
