import Ternary.MountainjayPoint

/-! Exactly the classes meeting another class are visible. -/
namespace Ternary.Mountainjay
open Lower Chart
set_option maxHeartbeats 4390000
set_option maxRecDepth 4396

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola Forktail Stoneturner Saltator Frogmouth
variable {d : Nat} {x y : Window d} {a b c : Box d} {L A B : List (Box d)}
variable {s t : Side} {u : Cut} {k : Nat}
open Chart.Step Mangotree Duskywing Coppersmith Crestedlark Turnstone
open Redhead
open Velvetwing
def OpenClass (L : List (Box d)) (a : Box d) :=
  ∃ b∈L, key a=key b ∧ ∃ c∈L, key b≠key c ∧ live b c

theorem same_class (L : List (Box d)) (e : key a=key b) :
    OpenClass L a ↔ OpenClass L b := by unfold OpenClass;rw [e]

theorem budget (h : CometCore.Twice L) (w : OpenClass L a) : 2^d≤flux L a := by
  obtain ⟨b,u,e,c,v,n,j⟩ := w
  obtain ⟨x,g⟩ := unique h u v e n j
  exact Velvetwing.floor h g

theorem shut (n : ¬OpenClass L a) : flux L a=0 := by
  have f (b) (u : b∈L) : memberOf a b*runoff L b=0 := by
    by_cases v : key a=key b
    · have t (c) (w : c∈L) : spill b c=0 := by
        unfold spill
        split
        · rfl
        next z => exact null_end (fun j => n ⟨b,u,v,c,w,z,j⟩)
      simp [runoff,Sittella.sum_eq t,total_const]
    simp [memberOf,v]
  rw [flux,Sittella.sum_eq f,total_const,Nat.zero_mul]

theorem iff_odd (h : CometCore.Twice L) :
    OpenClass L a ↔ ∃ x, CometInd.charge (memberOf a) L x%2=1 := by
  constructor
  · rintro ⟨b,u,e,c,v,n,j⟩
    exact unique h u v e n j
  rintro ⟨x,w⟩
  apply Classical.byContradiction
  intro n
  have t := Velvetwing.floor h w
  rw [shut n] at t
  have := Nat.two_pow_pos d
  omega

end Ternary.Mountainjay
