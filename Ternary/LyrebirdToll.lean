import Ternary.KeaLimit

/-! Odd contributions of one pair direction at a mark-free window. -/
namespace Ternary.Lyrebird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea DawnDim CometCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


/-- Contribution from traces having a pair on the specified axis.
The halving is done per occurrence, after checking for a pair. -/
def toll (i : Fin d) (w : Window d) (b : Box d) :=
  if DawnMix.size (axis b i)=2 then vol w b/2 else 0

def Hot (A : List (Box d)) (i : Fin d) (w : Window d) :=
  axis w i=none ∧ Active.count A w=0 ∧ total A (toll i w)%2=1

def Signal (A : List (Box d)) (i : Fin d) := ∃ w, Hot A i w

def Sends (A : List (Box d)) (i j : Fin d) :=
  i≠j ∧ ∃ w, Hot A i w ∧ axis w j=none

theorem star_view {w : Window (d+1)} (e : axis w i=none) :
    ∃ x : Window d, w=KiteFace.star i x := by
  induction d with
  | zero =>
    rw [show i=0 by omega] at *
    change w.1=none at e
    exact ⟨(),Prod.ext e rfl⟩
  | succ d ih =>
    cases i using Fin.cases with
    | zero =>
      change w.1=none at e
      exact ⟨w.2,Prod.ext e rfl⟩
    | succ i =>
      obtain ⟨x,h⟩ := ih (i:=i) (w:=w.2) e
      exact ⟨(w.1,x),Prod.ext rfl h⟩

theorem toll_eq (L : List (Box (d+1))) (i : Fin (d+1)) (x : Window d) :
    total L (toll i (KiteFace.star i x)) =
      sum3 (fun v => total (bucket L i (.omitOne v)) (vol x)) := by
  simp only [sum3,bucketSum,←total_plus]
  apply congrArg (total L)
  funext b
  unfold toll
  rw [KiteFace.free]
  cases e : axis b i with
  | one t =>
    simp [show DawnMix.size (.one t)=1 from side_mass _]
  | omitOne t =>
    rw [show DawnMix.size (.omitOne t)=2 from side_mass _]
    have a : t=0 ∨ t=1 ∨ t=2 := (by decide : ∀ a : Fin 3, a=0 ∨ a=1 ∨ a=2) t
    rcases a with rfl|rfl|rfl <;> simp

end Ternary.Lyrebird
