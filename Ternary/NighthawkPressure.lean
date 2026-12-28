import Ternary.NighthawkSignals

/-! A surviving low-only point consumes each letter in the trigger line. -/
namespace Ternary.Nighthawk
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
variable {α : Type} {S : List α} {f : α → Signal d}
  {g : α → Signal (d+1)} {V : List (List (Box d))}

theorem low_only {u : Signal d} (h : Strong u) (w) : pressure u w=0 := by
  rw [pressure,ite_eq_left h]

theorem along_letter (u : Signal (d+1)) (a) (x : Point d) :
    pressure (cut u (some a)) (Nene.here x)≤pressure u (Nene.here (d:=d+1) (a,x)) := by
  by_cases e : Strong u
  · rw [low_only (high_letter e a)];exact Nat.zero_le _
  rw [pressure,pressure,ite_eq_right e]
  split
  · exact Nat.zero_le _
  exact Nat.le_refl _

theorem unspent (L : List (Box (d+1))) (p : Twice L) (q : DoubleSide L)
    (x : Point d) (a : Fin 3) :
    firstBit (Row L) (Nene.here x)≤bit L (some a,Nene.here x) := by
  have v := Nene.full_line (even p) q (Nene.here x)
  rw [trace_sum] at v
  have u (a : Fin 3) : total L (vol (d:=d+1) (some a,Nene.here x))=0 ∨
      total L (vol (d:=d+1) (some a,Nene.here x))=2 := by
    have y : total L (vol (d:=d+1) (some a,Nene.here x))=tally L (a,x) :=
      Nene.trace_point L (a,x)
    rw [y];exact p _
  have h := u 0;have e := u 1;have k := u 2
  unfold bit
  rcases show a=0 ∨ a=1 ∨ a=2 by omega with rfl|rfl|rfl <;> omega

theorem unspent_high {u : Signal (d+1)} (e : Strong u) (x : Point d) (a : Fin 3) :
    pressure (cut u none) (Nene.here x)≤u (some a,Nene.here x) := by
  obtain ⟨C,h,p,rfl⟩ := e
  rcases fork h with q|⟨v,t⟩
  · rw [star_pair q,pressure];split
    · exact Nat.zero_le _
    exact unspent C p q x a
  rw [star_single t,low_only (show Strong (bit (crop (some v) C)) from
      ⟨_,panel_sub h (crop_row _ _),project_twice p v,rfl⟩)]
  exact Nat.zero_le _

end Ternary.Nighthawk
