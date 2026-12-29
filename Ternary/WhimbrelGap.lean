import Ternary.WhimbrelChord

/-! A letter-side pentagon forces a surviving link through equal pairs. -/
namespace Ternary.Whimbrel
open Lower Chart
set_option maxHeartbeats 3920000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}
theorem shared {s t l : Side} {i : Fin 3} (m : mode s t=some i) (j : On t l (some i)) :
    On s l (some i) := by
  cases s with
  | one a => contradiction
  | omitOne a =>
    cases t with
    | one b => contradiction
    | omitOne b =>
      revert m j
      cases l with
      | one c | omitOne c => revert i a b c;decide +kernel

theorem Change.carryover (v : Change a b y x) (t : Mark b c x) (k : Mark a c y) :
    Mark a c x := by
  obtain ⟨f,i,m,_,u,w⟩ := v
  exact (u a c k).2 (shared m (w b c t).1)

theorem Change.gap (v : Change a b y x)
    (j : Mark b c x) (k : Mark c r x) (l : Mark r s x) (n : Mark s a x)
    (p : ¬Mark c r y) (q : ¬Mark r s y) : Mark b c y ∨ Mark s a y := by
  by_cases f : Mark b c y
  · exact .inl f
  by_cases g : Mark s a y
  · exact .inr g
  obtain ⟨F,i,m,_,_,w⟩ := v
  have eq (b c) (a : Mark b c x) (z : ¬Mark b c y) : F b=F c :=
    same (w b c a).1 (fun t => z ((w b c a).2 t))
  exact False.elim (diff m ((eq b c j f).trans ((eq c r k p).trans
    ((eq r s l q).trans (eq s a n g)))).symm)

end Ternary.Whimbrel
