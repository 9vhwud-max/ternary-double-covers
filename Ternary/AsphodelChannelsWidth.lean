import Ternary.AsphodelPathsPairExcluded

/-! The incidence widths are supported on active rows. -/
namespace Ternary.AsphodelChannels
open Cycle Lift
set_option maxHeartbeats 16760000
set_option maxRecDepth 16766

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelPulse AsphodelTrit AsphodelLetter AsphodelRemainderPair
open AsphodelChoice AsphodelPathsPair
variable {d : Nat} {L : List (Box d)} {z v : Window d} {i j k l : Fin d}
noncomputable def arrival (L : List (Box d)) (i k : Fin d) (z : Window d) :=
  test (Rise L z i k)

noncomputable def width (L : List (Box d)) (z : Window d) (k : Fin d) :=
  sumI (fun i => arrival L i k z)

def active (L : List (Box d)) (z : Window d) := sumI (live L z)

noncomputable def population (L : List (Box d)) (z : Window d) :=
  sumI (width L z)

theorem arrival_row (g : Upright L) (z : Window d) (i k : Fin d) :
    arrival L i k z≤live L z k := by
  by_cases p : Rise L z i k
  · rw [arrival,yes p,as_live g p.row];omega
  rw [arrival,no p]; exact Nat.zero_le _

theorem width_row (g : Upright L) (z : Window d) (k : Fin d) :
    width L z k≤d*live L z k := by
  have h := sumI_mono (fun i => arrival_row g z i k)
  rwa [axes_const] at h

end Ternary.AsphodelChannels
