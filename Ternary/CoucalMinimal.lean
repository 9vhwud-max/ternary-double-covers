import Ternary.CoucalCompress

/-! A minimum ordinary part survives no independent-set elimination at equal cost. -/
namespace Ternary.Coucal
open Lower Chart
set_option maxHeartbeats 4560000
set_option maxRecDepth 4566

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
/-- At this total cost or lower no fewer ordinary occurrences suffice. -/
def Reduced (L M : List (Box d)) :=
  ∀ A N : List (Box d), DawnMix.Mixed A N → A.length+N.length≤L.length+M.length →
    L.length≤A.length

theorem reduce {L M : List (Box d)} (h : DawnMix.Mixed L M) :
    ∃ A N : List (Box d), DawnMix.Mixed A N ∧ Reduced A N ∧
      A.length+N.length≤L.length+M.length ∧ A.length≤L.length := by
  by_cases z : Reduced L M
  · exact ⟨L,M,h,z,Nat.le_refl _,Nat.le_refl _⟩
  have step : ∃ B V : List (Box d), DawnMix.Mixed B V ∧
      B.length+V.length≤L.length+M.length ∧ B.length<L.length := by
    apply Classical.byContradiction
    intro n
    exact z fun B V t u => Nat.le_of_not_gt fun v => n ⟨B,V,t,u,v⟩
  obtain ⟨B,V,t,u,v⟩ := step
  obtain ⟨A,N,a,b,c,e⟩ := reduce t
  exact ⟨A,N,a,b,by omega,by omega⟩
termination_by L.length

theorem obstruction (h : DawnMix.Mixed L M) (z : Reduced L M)
    (s : Ploverling.Split L (A++B) C) (u : Independent A)
    (p : 0 < (A++B).length) : B.length<CometInd.edges B := by
  obtain ⟨N,w,t⟩ := transfer h s u
  have y := s.size
  rw [List.length_append] at y
  apply Nat.lt_of_not_ge
  intro v
  have := z C N t (by omega)
  rw [List.length_append] at p
  omega

theorem global (A : List (Box d)) : Ploverling.Split A A [] := by
  exact ⟨by simp,by simp [Ploverling.Apart]⟩

end Ternary.Coucal
