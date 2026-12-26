import Ternary.MurreTrace

/-! All-star exterior symbols give a clean panel for every all-pair trace. -/
namespace Ternary.Murre
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Lapwing
open scoped Classical
variable {d k m : Nat} {α : Type}

def newAxis : (k : Nat) → Fin d → Fin (d+k)
  | 0,i => i
  | k+1,i => (newAxis k i).succ

theorem read_new (k : Nat) (x : Window d) (i : Fin d) :
    axis (glue (sky k) x) (newAxis k i) = axis x i := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem put_new (k : Nat) (x : Window d) (i : Fin d) (v : Cut) :
    put (glue (sky k) x) (newAxis k i) v = glue (sky k) (put x i v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((none : Cut),put (glue (sky k) x) (newAxis k i) v) =
      ((none : Cut),glue (sky k) (put x i v))
    rw [ih]

theorem parent (i : Fin (d+1)) (w : Window d) :
    axis (extendAt w i none) i = none := by
  induction d with
  | zero => rw [show i = 0 by omega];rfl
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih i w.2

theorem replace (i : Fin (d+1)) (x : Point d) (v : Fin 3) :
    child (extendAt (letter x) i none) i v = letter (extendAt x i v) := by
  induction d with
  | zero => rw [show i = 0 by omega];rfl
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change (some x.1,child (extendAt (letter x.2) i none) i v) =
        (some x.1,letter (extendAt x.2 i v))
      rw [ih]

theorem stay (x : Window d) (i : Fin d) (e : axis x i = none) :
    put x i none = x := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero =>
      change x.1 = none at e
      change ((none : Cut),x.2) = (x.1,x.2)
      rw [e]
    | succ j =>
      change (x.1,put x.2 j none) = _
      rw [ih x.2 j e]
      rfl

theorem ap_zero (b : Box d) (p : Wall.AllPair b) (w : Window d)
    (i : Fin d) (e : axis w i = none) : vol w b % 2 = 0 := by
  obtain ⟨v,g⟩ := only_pair b p i
  obtain ⟨t,h⟩ := Active.factor w b i
  have a := h none
  have k : ∀ j, overlap none (Side.omitOne j) = 2 := by decide
  rw [stay w i e,g,k] at a
  omega

def Clean (d k : Nat) (L : List (Box (d+k))) :=
  ∀ (w : Window d) (i : Fin d), axis w i = none → Active.count L (glue (sky k) w) = 0

theorem clean_panel (A : List (Box d)) (h : ∀ z ∈ A, Wall.AllPair z)
    (k : Nat) (L : List (Box (d+k))) (e : strip d k L = A) : Clean d k L := by
  intro w i s
  rw [marked_strip,e]
  change total A (fun b => vol w b % 2) = 0
  clear e
  induction A with
  | nil => rfl
  | cons z A ih =>
    rw [total_cons,ap_zero z (h z List.mem_cons_self) w i s,Nat.zero_add]
    exact ih (fun b m => h _ (List.mem_cons_of_mem z m))

end Ternary.Murre
