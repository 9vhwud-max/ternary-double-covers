import Ternary.QuailthrushComponents

/-! The only exceptional closed components have exactly three occurrences. -/
namespace Ternary.Quailthrush
open Lower Chart
set_option maxHeartbeats 4540000
set_option maxRecDepth 4546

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
def NoThree (L : List (Box d)) :=
  ∀ b∈L, ¬OpenClass L b → Pochard.size L b≠3

theorem three_iff (L : List (Box d)) :
    closed Pinefinch.tri L=0 ↔ NoThree L := by
  constructor
  · intro h b u v t
    have z := member (closedAt Pinefinch.tri L) u
    unfold closed at h
    rw [h,closedAt,ite_eq_right v,t] at z
    exact (by decide : ¬Pinefinch.tri (3-1)≤0) z
  intro h
  have t (b) (u : b∈L) : closedAt Pinefinch.tri L b=0 := by
    unfold closedAt
    split
    · rfl
    next v =>
      have := h b u v
      unfold Pinefinch.tri
      split <;> omega
  rw [closed,Sittella.sum_eq t,total_const,Nat.zero_mul]

theorem without_triangle (h : CometCore.Twice L) (t : NoThree L)
    (v : 17*CometInd.edges L≤43*L.length) : CometCore.weight L≤2^d*L.length := by
  apply degree h
  rw [(three_iff L).mpr t]
  omega

theorem at_least (L : List (Box d)) :
    14*closed (fun _ => 1) L ≤ closed Pinefinch.saving L+14*closed Pinefinch.tri L := by
  unfold closed
  rw [←total_scale,←total_scale,←total_plus]
  apply total_le
  intro b _
  unfold closedAt
  split
  · simp
  by_cases e : Pochard.size L b-1=2
  · rw [e];decide
  have := (Pinefinch.separate _ e).1
  simp only [Nat.mul_one]
  omega

end Ternary.Quailthrush
