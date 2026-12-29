import Ternary.RedbirdOptimal

/-! Replace an arbitrary selected union and the remaining edge cells. -/
namespace Ternary.Longclaw
open Lower Chart
set_option maxHeartbeats 4600000
set_option maxRecDepth 4606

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
/-- The auxiliary list partitions the union, without multiplicity. -/
def Partition (A N : List (Box d)) :=
  ∀ p, (tally A p=0 ∧ tally N p=0) ∨ (0<tally A p ∧ tally N p=1)

theorem parts (u : Partition A N) (h : CometCore.Twice (A++B)) :
    ∃ Q : List (Box d), Q.length=N.length+CometInd.edges B ∧
      ∀ p, 2*tally Q p=tally (A++B) p := by
  obtain ⟨D,g,m⟩ := edge_cells B
  refine ⟨N++D,by rw [List.length_append,g],?_⟩
  intro p
  have e (V W : List (Box d)) : tally (V++W) p=tally V p+tally W p := by simp [tally]
  have k := h p
  rw [e] at k
  rw [e,e]
  have := u p
  have r := m p
  rcases (show tally B p=0 ∨ tally B p=1 ∨ tally B p=2 by omega) with v|v|v <;>
    rw [v] at r <;> omega

theorem budget (h : DawnMix.Mixed L M) (z : Reduced L M)
    (s : Ploverling.Split L (A++B) C) (u : Partition A N)
    (p : 0<(A++B).length) : (A++B).length<N.length+CometInd.edges B := by
  obtain ⟨D,g,m⟩ := parts u (s.left (Pipipi.ordinary h))
  have w : DawnMix.Mixed C (M++D) := by
    intro q
    have e : tally (M++D) q=tally M q+tally D q := by simp [tally]
    have := s.mass q
    have := h q
    have := m q
    omega
  have := s.size
  apply Nat.lt_of_not_ge
  intro r
  have := z _ _ w (by rw [List.length_append];omega)
  omega

end Ternary.Longclaw
