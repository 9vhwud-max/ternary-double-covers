import Ternary.CurassowLine

/-! Nonzero low bits are always detected by the recursive floor price. -/
namespace Ternary.Curassow
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird

theorem line_lower {u : Cut} {w : Window d}
    (h : cut (firstBit L) u w=1) :
    2 ≤ Greylag.four (fun v => cut (firstBit L) v w) := by
  have e := sum_even L w
  simp only [Greylag.four] at *
  rcases show u=none ∨ u=some 0 ∨ u=some 1 ∨ u=some 2 by
    cases u with
    | none => simp
    | some a => rcases show a=0 ∨ a=1 ∨ a=2 by omega with rfl|rfl|rfl <;> simp
  with rfl|rfl|rfl|rfl <;> omega

theorem presence (A : List (Box d)) (w : Window d) :
    firstBit A w≤save (firstBit A) := by
  induction d with
  | zero =>
    cases w;change firstBit A ()≤firstBit A ()%2
    have := digit A ();omega
  | succ d ih =>
    obtain ⟨u,w⟩ := w
    change cut (firstBit A) u w≤_
    have e : cut (firstBit A) u w≤1 := digit _ _
    by_cases z : cut (firstBit A) u w=0
    · omega
    have k := line_lower (show cut (firstBit A) u w=1 by omega)
    have p (v) : cut (firstBit A) v w≤save (cut (firstBit A) v) := by
      rw [low_child];exact ih _ _
    have := Nat.le_trans k (four_mono p)
    rw [save];omega

theorem detected (h : Panel A) : save (firstBit A)=1 ↔ ∃ w, firstBit A w=1 := by
  constructor
  · intro y;apply Classical.byContradiction;intro z
    have k : firstBit A=(fun _ => 0) := by
      funext w;have := digit A w;have : firstBit A w≠1 := fun e => z ⟨w,e⟩
      omega
    rw [k,blank] at y
    omega
  rintro ⟨w,x⟩
  have := presence A w
  have : save (firstBit A)≤1 := low_price h
  omega

end Ternary.Curassow
