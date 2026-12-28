import Ternary.TurnicidRoom

/-! Summing the letter charges under a five-slot ceiling. -/
namespace Ternary.Turnicid
open Lower Chart
set_option maxHeartbeats 2700000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot Sungrebe Sparrowhawk Robinchat Pomarine
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}
variable {b c : Box d}
open scoped Classical

def Mid (d : Nat) :=
  ∀ {L M : List (Box d)} {T R : List (Sheet d)},
    Even L → Uses L T → Filled [L] M R → T.length+R.length≤5 → R.length≤3 →
      Price [L] M R R.length

def atLetter (Q : List (Sheet (d+1))) (v : Fin 3) :=
  if 2≤(cutSheets (some v) Q).length then 1 else 0

def charges (Q : List (Sheet (d+1))) (F : List (Sheet d)) : Cut → Nat
  | some v => atLetter Q v
  | none => if 2≤total Q extra then 0 else (child Q F none).length

theorem tally_letters (Q : List (Sheet (d+1))) :
    2*(atLetter Q 0+atLetter Q 1+atLetter Q 2)≤2*Q.length+total Q extra ∧
    atLetter Q 0+atLetter Q 1+atLetter Q 2≤3 ∧
    (Q.length=1 → atLetter Q 0+atLetter Q 1+atLetter Q 2=0) := by
  have each (i) : 2*atLetter Q i≤(cutSheets (some i) Q).length ∧ atLetter Q i≤1 := by
    unfold atLetter;split <;> omega
  have h := sheet_total Q
  simp only [Greylag.four] at h
  have := each 0
  have := each 1
  have := each 2
  have := cut_bound Q (some 0)
  have := cut_bound Q (some 1)
  have := cut_bound Q (some 2)
  omega

theorem spend {F : List (Sheet d)} (ho : Oppose S)
    (hh : S.length+Q.length≤5) (hq : 1≤Q.length)
    (hf : (cutSheets none S).length+F.length≤S.length) :
    total Q extra+Greylag.four (charges Q F) ≤ 2*Q.length+1 := by
  have ht := (no_full ho).1
  have hr := (slot_count Q).2
  have hc : (child Q F none).length=(cutSheets none Q).length+F.length := by
    simp [Flycatcher.child]
  have := tally_letters Q
  simp only [Greylag.four,charges]
  split
  · omega
  by_cases h : Q.length=1
  · omega
  omega

end Ternary.Turnicid
