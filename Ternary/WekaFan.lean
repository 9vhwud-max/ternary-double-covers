import Ternary.CraneStandard

/-! A mask-independent pressure window is read off from four ordinary mark counts. -/
namespace Ternary.Weka
open Lower Chart
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill Fernbird
/-- The mark counts on the four entries of a single coordinate line.
They are formed before any projection. -/
def Pressure (A : List (Box d)) (i : Fin d) (x : Window d) :=
  axis x i=none ∧ Active.count A x=0 ∧
  ∃ y : Cut → Window d, (∀ u, axis (y u) i=u) ∧
    (∀ u k, k≠i → axis (y u) k=axis x k) ∧
    Greylag.four (fun u => Active.count A (y u))%4=2

def Spoke (A : List (Box d)) (i k : Fin d) :=
  k≠i ∧ ∃ x, Pressure A i x ∧ axis x k=none

theorem four_total (L : List (Box (d+1))) (j : Fin (d+1)) (x : Window d) :
    Greylag.four (fun u => Active.count L (extendAt x j u))=
    2*(Active.count (singles L j) x+sum3 (fun v => Active.count (column L j v) x)) := by
  rw [Treecreeper.fan]
  congr 1
  change _ = Active.count (takeCut L j none) x+_
  simp only [Active.count,take_price,sum3,column,bucketSum,←total_plus]
  apply congrArg (total L);funext b
  have g : ∀ v, shows none (.one v)=1 := by decide
  have h : ∀ v, shows none (.omitOne v)=0 := by decide
  cases axis b j with
  | one v | omitOne v =>
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> simp [g,h]

theorem line_bit (p : FlareCut.Balanced L) (x : Window d)
    (a : Active.count (singles L j) x=0) :
    Greylag.four (fun u => Active.count L (extendAt x j u))%4=2 ↔ flow L j x%2=1 := by
  have := common p a 0
  have := common p a 1
  have := common p a 2
  rw [four_total,a,sum3]
  omega

theorem equality {x y : Window d} (e : ∀ i, axis x i=axis y i) : x=y := by
  induction d with
  | zero => cases x;cases y;rfl
  | succ d ih =>
    exact Prod.ext (e 0) (ih (fun i => e i.succ))

theorem exact_test (p : FlareCut.Balanced L) (x : Window d) (j : Fin (d+1)) :
    Pressure L j (extendAt x j none) ↔
      Active.count (singles L j) x=0 ∧ flow L j x%2=1 := by
  constructor
  · rintro ⟨_,a,y,t,r,e⟩
    rw [count_cut] at a
    have l (u : Cut) : y u=extendAt x j u := by
      apply equality
      intro k
      by_cases h : k=j
      · subst k;rw [at_new,t]
      obtain ⟨i,rfl⟩ := old_onto j k h
      rw [r _ _ h,old_window,old_window]
    rw [funext l] at e
    exact ⟨a,(line_bit p x a).mp e⟩
  rintro ⟨a,m⟩
  refine ⟨at_new _ _ _,by rw [count_cut];exact a,extendAt x j,at_new x j,?_,(line_bit p x a).mpr m⟩
  intro u k h
  obtain ⟨i,rfl⟩ := old_onto j k h
  rw [old_window,old_window]

end Ternary.Weka
