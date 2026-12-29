import Ternary.PardaloteCritical

/-! Sufficiency of the local price problem, and necessity of its failure at a critical size. -/
namespace Ternary.Pardalote
open Lower Chart
set_option maxHeartbeats 3060000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Parrotbill Woodswallow
variable {j : Fin (d+1)} {u : Cut} {k n : Nat} {f : Fin n → Fin d}
open Malkoha
open Songlark
theorem obstruction (h : Double A) (z : A.length≤2^d) :
    ∃ n, ∃ f : Fin n → Fin d, Critical A f := by
  have m : Mixed A [] := by intro x;rw [h x];rfl
  have p : FlareCut.Balanced A := by intro x;rw [h x]
  apply necessary p (Quartz.fills m)
  have := Nat.two_pow_pos d
  simp only [List.length_nil,live]
  split <;> omega

theorem general (p : FlareCut.Balanced A) (h : Fills A M)
    (s : ∀ n, 5≤n → n≤d → Crane.Standard n) :
    2^d+live A≤A.length+M.length := by
  refine Creeper.sufficient p h ?_
  intro n b g a _ _
  by_cases k : n≤4
  · exact Crane.small b k
  apply s n (by omega)
  have r := width ((injective_map g a _).mpr (List.nodup_finRange n))
  simpa using r

theorem sufficient (h : Double A) (s : ∀ n, 5≤n → n≤d → Crane.Standard n) :
    2^d<A.length := by
  have m : Mixed A [] := by intro x;rw [h x];rfl
  have t := general (fun x => by rw [h x]) (Quartz.fills m) s
  have := Nat.two_pow_pos d
  simp only [List.length_nil,live] at t
  split at t <;> omega

end Ternary.Pardalote
