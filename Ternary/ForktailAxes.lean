import Ternary.ForktailProduct

/-! The two intersection sides cannot both lose the apex. -/
namespace Ternary.Forktail
open Lower Chart
set_option maxHeartbeats 3770000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Shortwing Hawkowl
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
theorem flip_letter {s t : Side} {i : Fin 3} {u : Cut}
    (m : mode s t=some i) (h : On s t u) :
    On s t (perm i u) ∧ (u=none ∨ u=some i) := by
  cases s with
  | one a => contradiction
  | omitOne a =>
    cases t with
    | one b => contradiction
    | omitOne b =>
      revert m h
      cases u with
      | none => revert a b i;decide +kernel
      | some c => revert a b i c;decide +kernel

theorem retain {s t l : Side} {i : Fin 3} (m : mode s t=some i)
    (a : On s l (some i)) (b : On t l (some i)) : On s l none ∨ On t l none := by
  cases s with
  | one j => contradiction
  | omitOne j =>
    cases t with
    | one k => contradiction
    | omitOne k =>
      revert m a b
      cases l with
      | one r | omitOne r => revert j k i r;decide +kernel

def Meet (s t l : Side) := ∃ j, s.hit j≠0 ∧ t.hit j≠0 ∧ l.hit j≠0

instance (s t l : Side) : Decidable (Meet s t l) :=
  inferInstanceAs (Decidable (∃ j, s.hit j≠0 ∧ t.hit j≠0 ∧ l.hit j≠0))

theorem block {s t l : Side} {u : Cut} (e : ¬Meet s t l) (a : On s t u)
    (b : On s l u) (c : On t l u) : u=none ∧ mode s t≠none := by
  cases u with
  | some i =>
    simp only [On,weight,cell] at a b c
    exact False.elim (e ⟨i,fun h => by simp [h] at a,fun h => by simp [h] at c,
      fun h => by simp [h] at b⟩)
  | none =>
    revert e a b c
    cases s with
    | one i | omitOne i =>
      cases t with
      | one j | omitOne j =>
        cases l with
        | one k | omitOne k => revert i j k;decide +kernel

end Ternary.Forktail
