import Ternary.AuroraRatio
import Ternary.AuroraDenseFinal

namespace Ternary.Aurora
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay Active.Refine.Foot Cascade RG Carrier
open scoped Classical
set_option maxHeartbeats 4000000

open AuroraDense
variable {n : Nat} {L : List (Box (n+1))}

def floorAt (L : List (Box (n+1))) (i : Fin (n+1)) (x : Window (n+1)) :=
  let y := shrink x i
  match axis x i with
  | none => count (oddSlice L i none) y
  | some a => count (bin L i (.one a)) y +
      (AuroraDense.score L i y - prescribed L i a y)

private theorem sibling (h : Double L) (i : Fin (n+1)) (y : Window n) (a : Fin 3) :
    count (bin L i (.one a)) y + (AuroraDense.score L i y - prescribed L i a y) ≤
      count (restrictList L i a) y := by
  have b := colour L i a y
  have t (j) : prescribed L i j y ≤ count (bin L i (.omitOne j)) y := by
    rw [←invisible h];omega
  have := t 0;have := t 1;have := t 2
  simp only [hidden,AuroraDense.score,sum3] at b ⊢
  rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;> omega

private theorem recover (x : Window (n+1)) (i : Fin (n+1)) :
    extendAt (shrink x i) i (axis x i) = x := by
  induction n with
  | zero => rw [show i=0 by omega];rfl
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change (x.1,extendAt (shrink x.2 j) j (axis x.2 j)) = x
      rw [ih];rfl

theorem forced (h : Double L) (i : Fin (n+1)) (x : Window (n+1)) :
    floorAt L i x ≤ count L x := by
  have e := oddSlice_count L i (shrink x i) (axis x i)
  rw [recover] at e
  rw [←e];unfold floorAt
  cases axis x i with
  | none => exact Nat.le_refl _
  | some a => exact sibling h i _ a

abbrev Selector (n : Nat) := Window (n+1) → Fin (n+1)
variable (L) (s : Selector n)

def flagged (x : Window (n+1)) := if 4 ≤ floorAt L (s x) x then 1 else 0

def rest (x : Window (n+1)) := floorAt L (s x) x - 4

variable {L}

theorem flagged_le (h : Double L) (x : Window (n+1)) : flagged L s x ≤ dark L x := by
  have := forced h (s x) x
  unfold flagged dark;split <;> split <;> omega

theorem rest_le (h : Double L) : census 1 1 (rest L s) ≤ census 1 1 (residue L) := by
  apply census_mono;intro x
  have := forced h (s x) x;unfold rest residue surplusMark;omega

theorem uncharged (h : Double L) (A : Bands (n+1)) (f : Table) (x : Window (n+1)) :
    flagged L s x * value A f x ≤ voidFee L A f x := by
  unfold flagged voidFee
  split
  · rename_i u
    have no : ¬ ∃ j, Gold L j x := by
      rintro ⟨j,r⟩
      have k := forced h (s x) x
      have := positive h r.1.1 (by omega)
      omega
    rw [ite_eq_right no,Nat.one_mul];exact Nat.le_refl _
  rw [Nat.zero_mul];exact Nat.zero_le _

end Ternary.Aurora
