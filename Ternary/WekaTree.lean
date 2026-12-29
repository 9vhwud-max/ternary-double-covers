import Ternary.WekaSpoke

/-! Conditional budgets on all proper descendants; only assigned stars must be closed. -/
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
/-- Covers the full tests, the nonpoint tests, and an odd witness. -/
structure Result (A : List (Box d)) : Prop where
  plain : ∀ M e, e≤1 → CheckAt A M e → Enough A M e
  firm : ∀ M B, CheckAt A M 1 → Vein A B → 2^d+1≤A.length+M.length

/-- All descendants including the current list. -/
def Tree : {d : Nat} → List (Box d) → Prop
  | 0, A => Result A
  | _+1, A => Result A ∧ ∀ i u, Tree (takeCut A i u)

/-- Proper descendants only. The current list need not satisfy the conclusion. -/
def Below : {d : Nat} → List (Box d) → Prop
  | 0, _ => True
  | _+1, A => ∀ i u, Tree (takeCut A i u)

theorem tree_iff : Tree A ↔ Result A ∧ Below A := by
  cases d with
  | zero => simp [Tree,Below]
  | succ => rw [Tree,Below]

theorem child (h : Below L) (i : Fin (d+1)) (v : Cut) :
    Tree (takeCut L i v) := by
  rw [Below] at h
  exact h i v

theorem fixed (h : Below L) (i : Fin (d+1)) (v : Fin 3) :
    Result (restrictList L i v) := (tree_iff.mp (child h i (some v))).1

theorem star (h : Below L) (i : Fin (d+1)) :
    Result (singles L i) := (tree_iff.mp (child h i none)).1

/-- Letter assignments need no closure condition. -/
def ClosedStars (A : List (Box d)) (X : Path (Fin d)) :=
  ∀ i, (i,none)∈X → ∀ k, Free X k → ¬Spoke A i k

structure Guard (A : List (Box d)) (X : Path (Fin d)) : Prop where
  even : FlareCut.Balanced A
  lower : Below A
  start : X=[] → Result A
  closed : ClosedStars A X

theorem descend (r : Guard L ((j,u)::relabel (old j) X)) : Guard (takeCut L j u) X := by
  obtain ⟨g,s⟩ := tree_iff.mp (child r.lower j u)
  refine ⟨take_even r.even _ _,s,fun _ => g,?_⟩
  intro i m k a z
  exact r.closed (old j i)
    (List.mem_cons_of_mem _ (relabel_mem.mpr ⟨(i,none),m,rfl⟩))
    _ (lift_free a j u) (moves z)

theorem stopped (r : Guard L ((j,none)::relabel (old j) X)) (k : Fin d)
    (a : Free X k) : ¬Spoke L j (old j k) :=
  r.closed j List.mem_cons_self _ (lift_free a j none)

end Ternary.Weka
