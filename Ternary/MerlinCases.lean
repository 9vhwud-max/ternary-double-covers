import Ternary.MerlinWalk

/-! Kernel evaluation of all six searches. Triple entries are shared across axes. -/
namespace Ternary.Merlin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit price Five
open Ibis hiding degree
open Wagtail hiding ledger room
open Finch
open Spruce (Ten)
variable {L : List (Box 5)} {s i j k l : Fin 5} {o : Fin 5 → Z}

open Wren (room)

set_option maxHeartbeats 40000000 in
theorem siftA : sweep chain=true := by decide +kernel

set_option maxHeartbeats 40000000 in
theorem siftB : sweep branch=true := by decide +kernel

set_option maxHeartbeats 40000000 in
theorem siftC : sweep spoke=true := by decide +kernel

set_option maxHeartbeats 40000000 in
theorem siftD : sweep splitSpokes=true := by decide +kernel

set_option maxHeartbeats 40000000 in
theorem siftE : sweep bridge=true := by decide +kernel

set_option maxHeartbeats 40000000 in
theorem siftF : sweep joined=true := by decide +kernel

theorem checked {p : Ten} (h : listed p=true) : sweep p=true := by
  rcases (listed_iff p).mp h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact siftA
  · exact siftB
  · exact siftC
  · exact siftD
  · exact siftE
  · exact siftF

theorem support_tables (H : Hub L s o) (c : C L 2=10) (t : C L 3=11) :
    ∃ i j k l, Zinc.Five s i j k l ∧
      survives (pairs5 L i j k l s) (triples5 L i j k l s)=true := by
  obtain ⟨i,j,k,l,fr,u⟩ := normal_form H c t
  exact ⟨i,j,k,l,fr,sweep_use _ _ (checked u) ((mass_triples L fr).trans t)
    (loss_bound H fr t) (row_test H fr)⟩

end Ternary.Merlin
