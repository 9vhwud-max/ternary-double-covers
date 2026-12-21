import Ternary.PrismLine

namespace Ternary.Prism
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay
open scoped Classical
set_option maxHeartbeats 4000000

/-- The visible list is prescribed only as a multiset.  No condition is
imposed on its prefix colours, multiplicity order or invisible boxes. -/
def Visible (L : List (Box 6)) := (oddSlice L 0 none).Perm VaultEx.raw

variable {L : List (Box 6)}

theorem reorder {α : Type} {A B : List α} (e : A.Perm B) (f : α → Nat) :
    total A f = total B f := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp only [total_cons,ih]
  | swap => simp only [total_cons];omega
  | trans _ _ a b => exact a.trans b

theorem prefixVolume {n : Nat} (A : List (Box (n+1))) (w : Window n) :
    total (oddSlice A 0 none) (vol w) + 2*field A 0 (none,w) =
      total A (vol (none,w)) := by
  have shrink0 (b : Box (n+1)) : shrink b 0 = b.2 := by cases n <;> rfl
  induction A with
  | nil => rfl
  | cons b A ih =>
    unfold oddSlice field at ih ⊢
    have s : ∀ v, overlap none (.one v) = 1 := by decide
    have p : ∀ v, overlap none (.omitOne v) = 2 := by decide
    cases e : b.1 <;>
      simp [axis,total_cons,vol,markAt,shrink0,s,p,e,isPair] at ih ⊢ <;> omega

theorem prefixField {n : Nat} (A : List (Box (n+1))) (w : Window n) (j : Fin n) :
    field A j.succ (none,w) % 2 = field (oddSlice A 0 none) j w % 2 := by
  have shrink0 (b : Box (n+1)) : shrink b 0 = b.2 := by cases n <;> rfl
  induction A with
  | nil => rfl
  | cons b A ih =>
    unfold oddSlice field at ih ⊢
    have s : ∀ v, overlap none (.one v) = 1 := by decide
    have p : ∀ v, overlap none (.omitOne v) = 2 := by decide
    cases e : b.1 <;>
      simp [axis,total_cons,markAt,shrink0,s,p,e] at ih ⊢ <;> omega

theorem Visible.tail (v : Visible L) (w : Window 5) (j : Fin 5) :
    field L j.succ (none,w) % 2 = field VaultEx.raw j w % 2 := by
  rw [prefixField,field,reorder v];rfl

theorem Visible.marks (v : Visible L) (w : Window 5) :
    count L (none,w) = VaultEx.N w := by
  change count L (extendAt w 0 none) = _
  rw [←oddSlice_count,count,reorder v]
  rfl

theorem Visible.flip (v : Visible L) (h : Double L) (w : Window 5) :
    field L 0 (none,w) % 2 = 1 ↔ total VaultEx.raw (vol w) % 4 = 0 := by
  have t := double_mod h (none,w)
  rw [←prefixVolume,reorder v] at t;omega

open Active.Wheel

theorem arrows (v : Visible L) (i j : Fin 5) (ne : i ≠ j) :
    changes L i.succ j.succ := by
  refine ⟨(none,origin),none,(v.tail origin i).trans (VaultEx.tileCenter i),?_⟩
  change field L j.succ (none,atCut i none) % 2 ≠ _
  rw [v.tail,v.tail,VaultEx.tileCenter,VaultEx.tileRays,ite_eq_right ne.symm];decide

theorem escape (v : Visible L) (h : Double L) : changes L (0 : Fin 5).succ 0 := by
  let a : Window 5 := (some 0,some 0,some 2,some 1,some 1,())
  let b : Window 5 := (some 1,some 0,some 2,some 1,some 1,())
  refine ⟨(none,a),some 1,(v.tail a 0).trans (by decide +kernel),?_⟩
  change field L 0 (none,b) % 2 ≠ field L 0 (none,a) % 2
  have p : field L 0 (none,a) % 2 = 1 := (v.flip h a).mpr (by decide +kernel)
  rw [p];exact mt (v.flip h b).mp (by decide +kernel)

/-- Any return arrow places all six axes in a single component. -/
theorem terminal (v : Visible L) (h : Double L) (w : Five L) (j : Fin 5) :
    ¬ changes L 0 j.succ := by
  intro e
  have to (k : Fin 5) : Path L 0 k.succ := by
    have a : Path L 0 j.succ := .step (.nil _) e
    by_cases b : j=k
    · subst j;exact a
    exact .step a (arrows v _ _ b)
  have back (k : Fin 5) : Path L k.succ 0 := by
    have a : Path L k.succ (0 : Fin 5).succ := by
      by_cases b : k=0
      · subst k;exact .nil _
      exact .step (.nil _) (arrows v _ _ b)
    exact .step a (escape v h)
  have f : component L 0 = fun _ => 1 := by
    funext k;cases k using Fin.cases with
    | zero => simp [component,Path.nil]
    | succ k => simp [component,to k,back k]
  have t := w 0
  rw [f] at t
  exact (by decide : ¬(6:Nat) ≤ 5) t

end Ternary.Prism
