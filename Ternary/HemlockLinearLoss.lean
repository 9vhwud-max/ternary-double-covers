import Ternary.HemlockPairNullity

/-! Price of one scalar equation. -/
namespace Ternary.HemlockLinear
open Cycle Lift
set_option maxHeartbeats 12910000
set_option maxRecDepth 12916

open TraceLine (Pt Even)
open TraceList (Null Free Linear Total reduceAt)
open IbisRegion (Set rank Within points)
open IbisSlice (comp)
open IbisOrder (cup)
open IbisFour (dim Supported)
open IbisPrice (full)
open IbisTilt (Incl cap)
open IbisCases (site scope)
open TwinstarMissing (less off)
open TwinstarCode (deg onSet)
variable {n d i j : Nat} {x y : Pt n} {A B C : List (Pt n)}
variable {U V J : Set n → Prop} {X Y Z W F G : Set n}
open HemlockRate (rate)
open HemlockPoint (Reads)
open HemlockTight (Bound Tight Positive)
open HemlockCross (Good)
open HemlockBounds (Common)
open HemlockRead (dot)
open HemlockPair (silent)
def check (U : Set n → Prop) (φ : Set n → Bool) (F : Set n) :=
  U F ∧ φ F=false

theorem one (u : Linear U) {φ : Set n → Bool}
    (p : ∀ F G, φ (fun x => F x ^^ G x) = (φ F ^^ φ G)) (Y : Set n) :
    deg U Y ≤ deg (check U φ) Y + 1 := by
  obtain ⟨A,_,s,a⟩ := TwinstarCode.exactSize (check U φ) Y
  rw [←a]
  by_cases h : Total (onSet U Y) A
  · exact Nat.le_trans (TwinstarField.lower u h) (Nat.le_succ _)
  have b : ∃ F, onSet U Y F ∧ Null A F ∧ ∃ x, F x=true := by
    apply Classical.byContradiction
    intro t
    apply h
    intro F f q x
    cases g : F x with
    | false => rfl
    | true => exact False.elim (t ⟨F,f,q,x,g⟩)
  obtain ⟨F,f,q,x,g⟩ := b
  have e : φ F = true := by
    cases c : φ F with
    | true => rfl
    | false =>
      have r := s F ⟨⟨f.1,c⟩,f.2⟩ q x
      rw [r] at g; contradiction
  apply TwinstarField.lower (A:=x::A) u
  intro G k m
  have l : Null A G := fun z t => m z (List.mem_cons_of_mem _ t)
  cases j : φ G with
  | false => exact s _ ⟨⟨k.1,j⟩,k.2⟩ l
  | true =>
    have r := TwinstarCode.linear u Y f k
    have t : onSet (check U φ) Y (fun z => F z ^^ G z) :=
      ⟨⟨r.1,by rw [p,e,j]; rfl⟩,r.2⟩
    have w := s _ t (fun z i => by simp [q z i,l z i]) x
    change (F x ^^ G x)=false at w
    rw [g,m x (by simp)] at w; contradiction

end Ternary.HemlockLinear
