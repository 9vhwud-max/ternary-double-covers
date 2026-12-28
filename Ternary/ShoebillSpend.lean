import Ternary.FulvettaSharp

/-! Every discarded half-unit forces the entire star contribution to vanish. -/
namespace Ternary.Shoebill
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
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}
open Bustard
variable {G : List (List (Box (d+1)))} {u v : Fin d}
open Bowerbird
variable {α : Type} {S : List α} {f : α → Signal d} {g : α → Signal (d+1)}

theorem off (q : DoubleSide L) : cut (firstBit L) none=(fun _ => 0) := by
  change cut (sheet L low) none=_
  rw [free q,zero_sheet]

theorem pay_drop {u : Signal (d+1)} (e : LegalBit u) :
    save (cut u none)+pulse u≤save u := by
  have g := Babbler.star_price e
  by_cases h : pulse u=1
  · rcases e with ⟨C,p,t,rfl⟩|⟨C,p,rfl⟩
    · rw [quiet p t] at h;contradiction
    have z := three p h
    rcases fork p with q|⟨v,q⟩
    · have k := split_save (firstBit C)
      rw [off q,blank];omega
    have t : Greylag.four (fun x => save (cut (firstBit C) x))=2*save (firstBit (Row C)) :=
      single q low rfl
    omega
  unfold pulse at h ⊢;omega

theorem drops (h : Good S g) :
    Railbird.base S (lower g none)+hits S g≤Railbird.base S g := by
  unfold Railbird.base hits
  rw [←total_plus]
  exact total_le _ _ _ (fun _ m => pay_drop (h _ m))

theorem short (L : List (Box (d+1))) (a : Cut) : (crop a L).length≤L.length := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons b L ih => rw [crop];split <;> simp only [List.length_cons] <;> omega

theorem charge (h : Good S g) (L : List (Box (d+1))) :
    2*(Railbird.base S (lower g none)+(crop none L).length)+
    (Railbird.base S (lower g (some 0))+(crop (some 0) L).length)+
    (Railbird.base S (lower g (some 1))+(crop (some 1) L).length)+
    (Railbird.base S (lower g (some 2))+(crop (some 2) L).length)≤
    3*(Railbird.base S g+L.length) := by
  have y := tariffs S g L
  rw [Greylag.four] at y
  have := drops h;have := short L none
  omega

end Ternary.Shoebill
