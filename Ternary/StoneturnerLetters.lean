import Ternary.ScaupMixed

/-! Four-letter tests for an incidence and for a matched pair. -/
namespace Ternary.Stoneturner
open Lower Chart
set_option maxHeartbeats 3860000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Riverchat Scaup
open Active.Refine.Foot.Offset.Carrier
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
def samePair (s t : Side) := if s=t then isPair s else 0
def drop (s t : Side) := isPair s-samePair s t
def both (s t : Side) (u : Cut) :=
  if overlap u s=1 ∧ overlap u t=1 ∧ Forktail.weight s t u=1 then 1 else 0
def big (s t : Side) (u : Cut) := if Forktail.weight s t u=2 then 1 else 0
def first (s t : Side) (u : Cut) :=
  if overlap u s=1 ∧ Forktail.weight s t u=1 then 1 else 0

def quad (f : Cut → Nat) := f none+(f (some 0)+f (some 1)+f (some 2))

def Hits (s t : Side) := ∃ i, s.hit i * t.hit i≠0

instance (s t : Side) : Decidable (Hits s t) :=
  inferInstanceAs (Decidable (∃ i, s.hit i * t.hit i≠0))

theorem column (s t : Side) :
    quad (big s t)=samePair s t ∧
    samePair s t + drop s t=isPair s ∧
    (Hits s t → quad (both s t)=(if s=t then 2 else 1) ∧
      2^(drop s t)*quad (first s t)=2 ∧
      (samePair s t=1 → quad (both s t)=2)) ∧
    (samePair s t=0 ∨ samePair s t=1) := by
  cases s with
  | one i | omitOne i =>
    cases t with
    | one j | omitOne j => revert i j;decide +kernel

theorem choices (s t : Side) (u : Cut) :
    let n := Forktail.weight s t u
    n=0 ∨ (n=1 ∧ overlap u s=1 ∧ overlap u t=1) ∨
    (n=1 ∧ overlap u s=2) ∨ (n=1 ∧ overlap u t=2 ∧ overlap u s=1) ∨
    (n=2 ∧ overlap u s=2 ∧ overlap u t=2) := by
  cases s with
  | one i | omitOne i =>
    cases t with
    | one j | omitOne j =>
      cases u with
      | none => revert i j;decide +kernel
      | some k => revert i j k;decide +kernel

end Ternary.Stoneturner
