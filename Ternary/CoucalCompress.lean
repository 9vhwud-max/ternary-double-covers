import Ternary.CoucalCells

/-! Replace disjoint vertices and the remaining edges of a component by masks. -/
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
/-- An independent list occupies disjoint boxes. Its internal edges are absent. -/
def Independent (L : List (Box d)) := ∀ p, tally L p≤1

theorem compress (h : CometCore.Twice (A++B)) (u : Independent A) :
    ∃ N : List (Box d), N.length=A.length+CometInd.edges B ∧
      ∀ p, 2*tally N p=tally (A++B) p := by
  obtain ⟨C,w,t⟩ := edge_cells B
  refine ⟨A++C,by rw [List.length_append,w],?_⟩
  intro p
  have r (L) : tally (A++L) p=tally A p+tally L p := by simp [tally]
  have k := h p
  rw [r] at k
  rw [r,r]
  have := u p
  have z := t p
  rcases (show tally B p=0 ∨ tally B p=1 ∨ tally B p=2 by omega) with e|e|e <;>
    rw [e] at z <;> omega

theorem transfer (h : DawnMix.Mixed L M) (s : Ploverling.Split L (A++B) C)
    (u : Independent A) :
    ∃ N : List (Box d), N.length=M.length+A.length+CometInd.edges B ∧ DawnMix.Mixed C N := by
  obtain ⟨D,w,t⟩ := compress (s.left (Pipipi.ordinary h)) u
  refine ⟨M++D,by rw [List.length_append,w,Nat.add_assoc],?_⟩
  intro p
  have g : tally (M++D) p=tally M p+tally D p := by simp [tally]
  have := h p
  have := s.mass p
  have := t p
  omega

end Ternary.Coucal
