import Ternary.MaskProbeExchange

/-! Remove an occurrence rather than a distinct box. -/
namespace Ternary.MaskGrid
open Cycle Lift
set_option maxHeartbeats 9050000
set_option maxRecDepth 9056

open Marshjay
open Larkjay (put same)
open Rustywing (Hue)
open Rainjay (alt away observe)
open Reedjay (sample)
open Snowjay (word form input)
open Waterjay (coord)
open MaskSource (mask)
open MaskPower (Wide)
variable {d : Nat}
open MaskWeight (gather)
open MaskShare (contact test flip edge turn still twice fixed)
open MaskFlow (base apex only)
open MaskQuery (spans stays crosses)
open MaskProbe (debt fee invoice burden)
variable {α : Type}

theorem detach {b : α} {L : List α} (m : b∈L) :
    ∃ R, (∀ c∈R, c∈L) ∧ ∀ f : α → Nat, gather L f=f b+gather R f := by
  obtain ⟨l,r,h⟩ := List.append_of_mem m
  refine ⟨l++r,?_,?_⟩
  · intro c n
    rcases List.mem_append.mp n with p|p
    · rw [h]; exact List.mem_append_left _ p
    rw [h]; exact List.mem_append_right _ (List.mem_cons_of_mem _ p)
  intro f
  simp only [h,gather,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
  omega

theorem pick {L : List α} {f : α → Nat} (h : 0<gather L f) :
    ∃ b∈L, 0<f b := by
  induction L with
  | nil => exact False.elim ((Nat.lt_irrefl 0) h)
  | cons b L ih =>
    change 0<f b+gather L f at h
    by_cases v : 0<f b
    · exact ⟨b,List.mem_cons_self,v⟩
    obtain ⟨c,m,q⟩ := ih (by omega)
    exact ⟨c,List.mem_cons_of_mem b m,q⟩

end Ternary.MaskGrid
