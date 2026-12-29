import Ternary.GreenfinchSeparation

/-! A necessary edge count for every possible deficit, even with multiple components. -/
namespace Ternary.Greenfinch
open Lower Chart
set_option maxHeartbeats 4680000
set_option maxRecDepth 4686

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
open Barnowl
open Whitecap
open Longclaw
open Weaverbird
open Waterpipit
open Beecreeper
open Treefinch
open Honeyguide
open Millbird
theorem credit (h : DawnMix.Mixed A M) (z : Reduced A M) :
    295*closed (fun _ => 1) A+179*closed (fun r => r-5) A≤closed gain A := by
  unfold closed
  rw [←total_scale,←total_scale,←total_plus]
  apply total_le
  intro b u
  unfold closedAt
  split
  · simp
  next y =>
    have v := Beecreeper.class_six h z u y
    have := (profile (Pochard.size A b-1) (by omega)).2
    simp only [Nat.mul_one]
    omega

theorem deficit (h : DawnMix.Mixed A M) (z : Reduced A M)
    (t : A.length+M.length+k≤2^d) :
    1440*A.length+2520*k+295*closed (fun _ => 1) A+179*closed (fun r => r-5) A≤
      568*CometInd.edges A := by
  have a := shortage h t
  rw [(three_iff A).mpr (none_three h z)] at a
  have := credit h z
  omega

theorem compensated (h : DawnMix.Mixed A M) (z : Reduced A M)
    (t : 568*CometInd.edges A<1440*A.length+2520+
      295*closed (fun _ => 1) A+179*closed (fun r => r-5) A) :
    2^d≤A.length+M.length := by
  apply Nat.le_of_not_gt
  intro n
  exact Nat.not_lt_of_ge (deficit (k:=1) h z n) t

theorem average (h : DawnMix.Mixed A M) (z : Reduced A M)
    (t : 71*CometInd.edges A≤180*A.length) :
    2^d≤A.length+M.length :=
  compensated h z (by omega)

theorem necessary (h : DawnMix.Mixed L M) (t : L.length+M.length<2^d) :
    ∃ A N : List (Box d), DawnMix.Mixed A N ∧ Reduced A N ∧
      A.length+N.length≤L.length+M.length ∧
      180*A.length+315≤71*CometInd.edges A := by
  obtain ⟨A,N,g,z,w,_⟩ := reduce h
  have := deficit (k:=1) g z (by omega)
  exact ⟨A,N,g,z,w,by omega⟩

end Ternary.Greenfinch
