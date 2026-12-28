import Ternary.DrongoFormula

/-! Classify any panel by its pair positions, including the empty case. -/
namespace Ternary.Fruitcrow
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow
variable {P : List (Box 3)} {V : List (List (Box 3))}

abbrev Pattern (d : Nat) := Word Bool d

/-- True for a pair slot. The singleton letters need not be recorded. -/
def shape : {d : Nat} → List (Box d) → Pattern d
  | 0, _ => ()
  | _+1, C => (C.all (fun b => decide (zed b.1=0)), shape (Row C))

def fits : {d : Nat} → List (Box d) → Pattern d → Prop
  | 0, _, _ => True
  | _+1, C, s =>
    (if s.1 then DoubleSide C else ∃ v, Single C v) ∧ fits (Row C) s.2

theorem fitting (h : Panel A) : fits A (shape A) := by
  induction d with
  | zero => trivial
  | succ d ih =>
    rw [fits,shape]
    refine ⟨?_,ih (panel_sub h (fun _ m => m))⟩
    split
    · next e => exact fun b m => of_decide_eq_true (List.all_eq_true.mp e b m)
    next e =>
      rcases fork h with r|r
      · exact False.elim (e (List.all_eq_true.mpr (fun b m => decide_eq_true (r b m))))
      exact r

theorem sub_fits {s : Pattern d} {B : List (Box d)} (h : fits A s)
    (u : B ⊆ A) : fits B s := by
  induction d with
  | zero => trivial
  | succ d ih =>
    rw [fits] at h ⊢
    have q : Row B ⊆ Row A := by
      intro b m;obtain ⟨c,l,rfl⟩ := List.mem_map.mp m;exact List.mem_map_of_mem (u l)
    refine ⟨?_,ih h.2 q⟩
    have a := h.1
    split at a
    · next e => rw [ite_eq_left e];exact fun b m => a b (u m)
    next e =>
      obtain ⟨v,a⟩ := a
      rw [ite_eq_right e];exact ⟨v,fun b m => a b (u m)⟩

end Ternary.Fruitcrow
