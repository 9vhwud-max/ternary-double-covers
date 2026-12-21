import Ternary.VaultBase

namespace Ternary.VaultEx
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
set_option synthInstance.maxSize 4096
private def dec6 : DecidableEq (Side × Side × Side × Side × Side × Side × Unit) := inferInstance
local instance : DecidableEq (Box 6) := dec6
set_option maxHeartbeats 2000000

/-- Marks the central star outside the wheel and admits a binary word on it. -/
private def live (u : Box 6) : Bool :=
  decide (edge (axis u 0) none = 1 ∧
    ∀ i : Fin 5, edge (axis u i.succ) (letter x b c i.succ 1) = 1 ∨
      edge (axis u i.succ) (letter x b c i.succ 2) = 1)

private theorem live_spec (u : Box 6) :
    live u = true ↔ Remote x u Fin.succ ∧
      ∀ i : Fin 5, Ink x b c u i.succ 1 ∨ Ink x b c u i.succ 2 := by
  rw [live,decide_eq_true_eq]
  refine and_congr_left' ⟨?_,fun h => h 0 (fun i => Ne.symm (Fin.succ_ne_zero i))⟩
  intro h i n
  cases i using Fin.cases with
  | zero => exact h
  | succ j => exact False.elim (n _ rfl)

private theorem noOuter (v : Fin 3) (A : List (Box 5)) :
    (layer (.omitOne v) A).filter live = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro t m
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
  intro h
  have n := ((live_spec _).mp h).1 0 (fun i => Ne.symm (Fin.succ_ne_zero i))
  change edge (.omitOne v) none = 1 at n
  exact (by decide +kernel : ∀ a, edge (.omitOne a) none ≠ 1) v n

private theorem survivors : L.filter live = layer (.one 0) (Active.Wheel.seed ++ six) := by
  simp only [L,List.filter_append,noOuter,List.append_nil]
  decide +kernel

private def shortSide (u : Box 6) := decide (∃ i : Fin 5, isPair (axis u i.succ) = 0)

open scoped Classical in
theorem sixOnly : secondaries L x b c Fin.succ = layer (.one 0) six := by
  have test : (fun t => decide (NewBox x b c t Fin.succ)) =
      fun t => shortSide t && live t := by
    funext t
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,Bool.and_eq_true,shortSide,decide_eq_true_eq,live_spec,NewBox]
    rw [← and_assoc,and_comm]
  unfold secondaries
  rw [test,← List.filter_filter,survivors]
  decide +kernel


/-- Necessary key tests: all inner letters are rejected and either
both outer letters are admitted or all three inner sides are pairs. -/
private def checkKey (r : Fin 5) (t : Box 6) :=
  let f := rot Fin.succ r
  decide ((∀ j, (j=0 ∨ j=1 ∨ j=3) → edge (axis t (f j)) (axis x (f j)) = 0) ∧
    ((∀ j, ¬(j=0 ∨ j=1 ∨ j=3) → edge (axis t (f j)) (axis x (f j)) ≠ 0) ∨
     (∀ j, (j=0 ∨ j=1 ∨ j=3) → isPair (axis t (f j)) = 1)))

private theorem testKey {r : Fin 5} {t : Box 6} (h : Key x t (rot Fin.succ r)) :
    checkKey r t = true := by
  apply decide_eq_true
  refine ⟨h.on3,?_⟩
  rcases h.mode with a|a
  · exact .inl a
  exact .inr fun j m => (a j m).2

private theorem blocked (r : Fin 5) :
    (layer (.one 0) (Active.Wheel.seed ++ six)).all (fun t => !(checkKey r t)) = true := by
  decide +revert +kernel

private def codeWord (k i : Fin 5) : Fin 3 :=
  if i=2 then (if k.val<2 then 1 else 2)
  else if i=4 then (if k=0 ∨ k=2 then 1 else 2) else 1

theorem noPanel (i : Fin 5) : ¬Spans L x b c (rot Fin.succ i) := by
  rintro ⟨k,n,q⟩
  have bins : Binary (codeWord k) := (by decide +kernel : ∀ k i, codeWord k i = 1 ∨ codeWord k i = 2) k
  have chk := (by decide +kernel : ∀ j, j≠4 →
      hitCode (codeWord j 2) (codeWord j 4) = j) k n
  obtain ⟨t,m,key,rm,ink⟩ := q _ bins chk
  have yes : live t = true := by
    apply (live_spec t).mpr
    refine ⟨?_,?_⟩
    · intro j out
      exact rm j (fun r => out (i+r))
    intro j
    obtain ⟨r,e⟩ := (by decide +kernel : ∀ i j : Fin 5, ∃ r, i+r=j) i j
    have g : Ink x b c t (i+r).succ (codeWord k r) := ink r
    rw [e] at g
    rcases bins r with a|a
    · left;rwa [a] at g
    right;rwa [a] at g
  have l : t ∈ L.filter live := List.mem_filter.mpr ⟨m,yes⟩
  rw [survivors] at l
  have z := List.all_eq_true.mp (blocked i) _ l
  simp [testKey key] at z

end Ternary.VaultEx
