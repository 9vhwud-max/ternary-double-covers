import Ternary.BarnowlClosed

/-! Local puncture and global deficit estimates in reduced covers. -/
namespace Ternary.Barnowl
open Lower Chart
set_option maxHeartbeats 4570000
set_option maxRecDepth 4576

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola Forktail Stoneturner Saltator Frogmouth
variable {d : Nat} {x y : Window d} {a b c : Box d} {L A B : List (Box d)}
variable {s t : Side} {u : Cut} {k : Nat}
open Chart.Step Mangotree Duskywing Coppersmith Crestedlark Turnstone
open Redhead
open Velvetwing
open Mountainjay
open Pochard
open Redshank
open Heronbill
variable {M : List (Box d)}
open Quailthrush
open Ploverling
variable {C N : List (Box d)}
open Coucal
theorem dense (h : DawnMix.Mixed L M) (z : Reduced L M)
    (s : Ploverling.Split L A C) (u : b∈A) :
    A.length+Shorelark.degree A b≤CometInd.edges A := by
  have w := List.perm_cons_erase u
  have g : Independent [b] := by
    intro x
    have := CometCore.hitBit b x
    simp [tally];omega
  have t := obstruction (A:=[b]) (B:=A.erase b) h z (reindex s w) g (by simp)
  have e : CometInd.edges A =
      total (A.erase b) (adj b)+CometInd.edges (A.erase b) :=
    Sittella.pairs_perm w adj Turnstone.reverse_adj
  have p := w.length_eq
  rw [List.length_cons] at p
  rw [(Shorelark.incident w).1]
  omega

theorem average (h : DawnMix.Mixed L M) (z : Reduced L M)
    (v : 17*CometInd.edges L≤43*L.length) : 2^d≤L.length+M.length :=
  Pipipi.triangle_free h v (none_three h z)

theorem reserve (h : DawnMix.Mixed L M) (z : Reduced L M) :
    36*closed (fun _ => 1) L≤closed Pinefinch.saving L := by
  unfold closed
  rw [←total_scale]
  apply total_le
  intro b u
  unfold closedAt
  split
  · simp
  next y =>
    have v := large h z u y
    have := (Pinefinch.separate (Pochard.size L b-1) (by omega)).2
    simp only [Nat.mul_one]
    omega

theorem deficit (h : DawnMix.Mixed L M) (z : Reduced L M)
    (t : L.length+M.length+k≤2^d) :
    430*L.length+756*k+36*closed (fun _ => 1) L≤170*CometInd.edges L := by
  have a := Pipipi.shortage h t
  rw [(three_iff L).mpr (none_three h z)] at a
  have := reserve h z
  omega

end Ternary.Barnowl
