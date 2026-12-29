import Ternary.BullfinchLetter

/-! A failed induction step forces the actual survivor price on each closed mixed block. -/
namespace Ternary.Bullfinch
open Lower Chart
set_option maxHeartbeats 3140000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {n : Nat} {X Y : Path (Fin n)} {u : Cut} {i : Fin n} {f : Fin n → Fin d}
open Broadbill Fernbird Songlark
open Parrotbill
variable {g : Fin n → Fin (d+1)}
open Goldeneye
variable {B : List (Box d)} {e : Nat}
theorem obstruction (q : Region f A M) (a : ∀ i, Tri A (f i))
    (w : A.length+M.length≤2^d)
    (r : A.length+M.length=2^d → CheckAt A M 0 ∨ ∃ B, Treecreeper.Vein A B) :
    Alarm (Songlark.toll f A M) := by
  have c := Honeysucker.root q
  refine ⟨q.block.pos,Honeysucker.regular q,by omega,?_,?_,?_⟩
  · intro i v
    have := paid q a (by decide : 1≤1) q.tests i v;omega
  · intro X s b y
    have := Honeysucker.plain q s b y (by decide : 1≤1) q.tests;omega
  intro z
  rcases r (by omega) with t|⟨B,t⟩
  · exact .inl (full q a t)
  exact .inr ⟨_,branch q t⟩

structure Stress (A M : List (Box d)) : Prop where
  even : FlareCut.Balanced A
  below : Weka.Below A
  fails : ¬Weka.Result A
  tests : CheckAt A M 1
  small : A.length+M.length≤2^d
  tie : A.length+M.length=2^d → CheckAt A M 0 ∨ ∃ B, Treecreeper.Vein A B

theorem stress (s : Weka.Below A) (p : FlareCut.Balanced A) (z : ¬Weka.Result A) :
    ∃ M, Stress A M := by
  apply Classical.byContradiction
  intro h
  apply z
  constructor
  · intro M e l t
    apply Classical.byContradiction
    intro w
    have : live A≤1 := by unfold live;split <;> decide
    unfold Enough at w
    refine h ⟨M,p,s,z,Monal.nonpoint t,by omega,?_⟩
    intro c
    have : e=0 := by omega
    subst e
    exact .inl t
  intro M B t v
  apply Classical.byContradiction
  intro w
  exact h ⟨M,p,s,z,t,by omega,fun _ => .inr ⟨B,v⟩⟩

theorem colours (r : Stress A M) {j : Fin d} (v : Solo A j) : Tri A j := by
  apply Classical.byContradiction
  intro e
  cases d with
  | zero => exact Fin.elim0 j
  | succ d => exact r.fails (Monal.missing r.below r.even v e)

theorem simultaneous (r : Stress A M) (b : Block A f) (a : ∀ i, Solo A (f i)) :
    Region f A M ∧ Alarm (Songlark.toll f A M) := by
  have q : Region f A M := ⟨b,r.even,r.below,r.tests⟩
  exact ⟨q,obstruction q (fun i => colours r (a i)) r.small r.tie⟩

theorem actual (s : Weka.Below A) (p : FlareCut.Balanced A)
    (b : Block A f) (a : ∀ i, Solo A (f i)) (z : ¬Weka.Result A) :
    ∃ M, Region f A M ∧ Alarm (Songlark.toll f A M) := by
  obtain ⟨M,w⟩ := stress s p z
  exact ⟨M,simultaneous w b a⟩

theorem result (s : Weka.Below A) (p : FlareCut.Balanced A)
    (b : Block A f) (a : ∀ i, Solo A (f i)) (e : Secure n) : Weka.Result A := by
  apply Classical.byContradiction
  intro z
  obtain ⟨M,_,h⟩ := actual s p b a z
  exact e _ h

end Ternary.Bullfinch
