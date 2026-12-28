import Ternary.RailbirdLetter

/-! Individual saving falls short by a whole unit, even beyond the linear parity price. -/
namespace Ternary.Railbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear

theorem even_price (e : Even A) (h : Panel A) :
    Greylag.live A+save (bit A)≤A.length := by
  induction d with
  | zero =>
    have z := e ()
    have k : total A (vol ())=A.length := by
      change total A (fun _ => 1)=_
      rw [total_const,Nat.one_mul]
    rw [k] at z
    change Greylag.live A+total A (vol ())/2%2%2≤A.length
    rw [k]
    unfold Greylag.live
    split
    · next q => rw [q];decide
    next q =>
      omega
  | succ d ih =>
    have g := four_mono (fun u => ih (even_crop e u) (panel_sub h (crop_row A u)))
    rw [crop_len] at g
    have := step e h
    rw [save]
    omega

theorem personal (e : Even A) (p : Twice A) (s : Bluethroat.Admissible A) :
    Greylag.live A+save (bit A)≤A.length := by
  by_cases q : Panel A
  · exact even_price e q
  have k : A.length≤13 := s.resolve_left q
  have x := Nat.lt_of_not_ge (fun b => q (equality_panel p k b))
  have z : 2^d*save (bit A)≤CometCore.weight A := mass _
  have v := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt z x)
  unfold Greylag.live
  split <;> omega

end Ternary.Railbird
