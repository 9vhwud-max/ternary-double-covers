import Ternary.MangotreeLetters

/-! A split edge has exactly half of its marks on the letters. -/
namespace Ternary.Mangotree
open Lower Chart
set_option maxHeartbeats 4180000
set_option maxRecDepth 4186

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {i : Fin d} {v : Fin 3} {u : Cut}
open Skatebird Forktail Stoneturner Saltator
variable {s t : Side}

theorem on_line (j : Fin (d+1)) (x : Window d) (b c : Box (d+1)) :
    2*Greylag.four (fun u => visibly j b c (extendAt x j u))=
      (1+samePair (axis b j) (axis c j))*Greylag.four
        (fun u => lit (extendAt x j u) b c) := by
  have e := congrArg (fun z => z*lit x (shrink b j) (shrink c j))
    (letter_count (axis b j) (axis c j))
  simp only [Greylag.four,Nat.mul_assoc,Nat.add_mul] at e
  simp only [Greylag.four,visibly,at_new,selected_eq,reduceCtorEq,ite_false,
    ite_true,Nat.add_zero,Nat.add_mul]
  exact e

theorem letter_hits (i : Fin d) (b c : Box d) :
    2*census 1 1 (visibly i b c) = (1+samePair (axis b i) (axis c i))*capacity b c := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    rw [←all_hits,transverse _ i,transverse (fun x => lit x b c) i,←census_mul,←census_mul]
    exact congrArg (census 1 1) (funext fun x => on_line i x b c)

theorem opened (h : isPair (axis b i)=1) (u : axis x i=none) :
    oddHit x b=0 := by
  by_cases r : oddHit x b=0
  · exact r
  have z := Cisticola.mark_test (Nat.pos_of_ne_zero r) i
  rw [u] at z
  have t : ∀ s : Side, isPair s=1 → Greylag.shows none s=0 := by
    intro s
    cases s with
    | one v | omitOne v => revert v;decide
  rw [t _ h] at z
  contradiction

theorem keep_end (h : isPair (axis b i)=1) (x : Window d) (c : Box d) :
    oddHit x b*visibly i b c x=endMark x b c := by
  unfold visibly endMark
  split
  · rename_i y;rw [opened h y,Nat.zero_mul,Nat.zero_mul]
  rfl

theorem keep_both (h : isPair (axis b i)=1) (x : Window d) (c : Box d) :
    oddHit x b*oddHit x c*visibly i b c x=DawnCut.bright x b c := by
  have w : oddHit x b=0 ∨ oddHit x b=1 := by unfold oddHit;omega
  have v : oddHit x c=0 ∨ oddHit x c=1 := by unfold oddHit;omega
  have e := keep_end h x c
  unfold endMark at e
  rcases w with w|w <;> rcases v with v|v <;>
    simp [DawnCut.bright,w,v] at e ⊢
  exact e

end Ternary.Mangotree
