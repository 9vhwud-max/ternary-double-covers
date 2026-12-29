import Ternary.HeronbillEleven

/-! An intersection graph with a single component pays no exception in the degree test. -/
namespace Ternary.Heronbill
open Lower Chart
set_option maxHeartbeats 4420000
set_option maxRecDepth 4426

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
def AllOpen (L : List (Box d)) :=
  ∀ a∈L, OpenClass L a

def JoinedGraph (L : List (Box d)) :=
  ∀ p : Box d → Prop, (∃ b∈L, p b) → (∃ c∈L, ¬p c) →
    ∃ b∈L, p b ∧ ∃ c∈L, ¬p c ∧ live b c

theorem clear (s : AllOpen L) (r : Nat) : exemptions r L=0 := by
  have t (b) (u : b∈L) : exempt r L b=0 := by simp [exempt,s b u]
  rw [exemptions,Sittella.sum_eq t,total_const,Nat.zero_mul]

theorem opened (h : Double L) (s : AllOpen L)
    (u : 17*CometInd.edges L≤43*L.length) : 2^d≤L.length := by
  apply Heronbill.sufficient h
  rw [clear s]
  omega

theorem one_key (g : JoinedGraph L) (t : ¬AllOpen L) :
    ∀ b∈L, ∀ c∈L, key b=key c := by
  have v : ∃ a∈L, ¬OpenClass L a := by
    apply Classical.byContradiction
    exact fun w => t (fun a z => Classical.byContradiction (fun u => w ⟨a,z,u⟩))
  obtain ⟨a,m,w⟩ := v
  have y (b) (p : b∈L) : key a=key b := by
    apply Classical.byContradiction
    intro e
    obtain ⟨b,u,r,c,v,j,z⟩ := g (fun q => key a=key q) ⟨a,m,rfl⟩ ⟨b,p,e⟩
    exact w ⟨b,u,r,c,v,fun k => j (r.trans k),z⟩
  exact fun b u c v => (y b u).symm.trans (y c v)

theorem one_type (a : key b=key c) : ¬MixedAxis b c := by
  induction d with
  | zero => exact fun g => g
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    rw [key,key] at a
    obtain ⟨z,e⟩ := Prod.mk.inj a
    rw [MixedAxis]
    exact fun u => u.elim (fun v => v (side_equal s t z).2.1) (ih e)

theorem connected (h : Double L) (g : JoinedGraph L)
    (u : 17*CometInd.edges L≤43*L.length) : 2^d≤L.length := by
  by_cases t : AllOpen L
  · exact opened h t u
  exact Frogmouth.threshold h (fun b p c q _ v =>
    False.elim (one_type (one_key g t b p c q) v)) (by omega)

end Ternary.Heronbill
