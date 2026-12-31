import Ternary.TraceDefectOne

/-! Two-index evaluation of an exclusive-or over a list. -/
namespace Ternary.TraceChord
open Cycle Lift
set_option maxHeartbeats 10280000
set_option maxRecDepth 10286

open TraceLine (Pt Hit Apart Even here there stay)
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
variable {F G : Pt n → Bool}
variable {w : ι → Pt n} {i j k l : ι}
open TraceBand (Thin Twice Inside)
open TracePath (link)
variable {r : ι} {u v : ι → Bool} {L : List ι}
open TraceFace (color Solo Sealed)
open TraceSplit (cell)
open TraceDefect (value All)
theorem both (d : Thin w) (h : L.Nodup) (s : i∈L) (t : j∈L)
    (v : i≠j) (b : Hit (w i) x) (c : Hit (w j) x) (u : ι → Bool) :
    value w u L x=(u i ^^ u j) := by
  induction L with
  | nil => simp at s
  | cons k L ih =>
    obtain ⟨z,e⟩ := List.nodup_cons.mp h
    by_cases f : k=i
    · subst k
      have g := (List.mem_cons.mp t).resolve_left (Ne.symm v)
      have q : ∀ a∈L, Hit (w a) x → a=j := by
        intro a m r
        exact (d v b c r).resolve_left (fun s => z (s ▸ m))
      rw [TraceDefect.value,TraceSplit.present b,TraceDefect.one e g c q]
      simp
    have l := (List.mem_cons.mp s).resolve_left (Ne.symm f)
    by_cases g : k=j
    · subst k
      have q : ∀ a∈L, Hit (w a) x → a=i := by
        intro a m r
        exact (d v b c r).resolve_right (fun s => z (s ▸ m))
      rw [TraceDefect.value,TraceSplit.present c,TraceDefect.one e l b q]
      simp [Bool.xor_comm]
    have a := (List.mem_cons.mp t).resolve_left (Ne.symm g)
    have m : ¬Hit (w k) x := fun r => g ((d v b c r).resolve_left f)
    rw [TraceDefect.value,TraceSplit.vacant m,ih e l a]
    simp

end Ternary.TraceChord
