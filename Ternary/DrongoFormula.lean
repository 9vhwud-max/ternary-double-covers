import Ternary.DrongoBarrier

/-! Names for all seven residual signals, including star windows. -/
namespace Ternary.Drongo
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow

def secant : Cut → Cut → Nat
  | some a, some b => if a=b then 0 else 1
  | _,_ => 0

def line : Cut → Cut → Cut → Nat
  | some a, some b, some c => if (a.val+b.val+c.val)%3=0 then 0 else 1
  | _,_,_ => 0

def single3 (i : Fin 3) (a b c : Cut) :=
  shows a (.one i)*shows b (.one i)*shows c (.one i)

def formula (a b c : Cut) : List Nat :=
  [single3 0 a b c,single3 1 a b c,single3 2 a b c,
   shows a (.one 0)*secant b c,shows b (.one 0)*secant a c,
   shows c (.one 0)*secant a b,line a b c]

def symbol (i : Fin 4) : Cut :=
  if h : i.val<3 then some ⟨i.val,h⟩ else none

theorem symbol_all (a : Cut) : ∃ i, symbol i=a := by
  cases a with
  | none => exact ⟨3,rfl⟩
  | some v => exact ⟨v.castSucc,by simp [symbol]⟩

theorem signature (a b c : Cut) :
    families.map (fun C => rowBit C (a,b,c,()))=formula a b c := by
  obtain ⟨a,rfl⟩ := symbol_all a
  obtain ⟨b,rfl⟩ := symbol_all b
  obtain ⟨c,rfl⟩ := symbol_all c
  revert a b c
  decide +kernel

theorem effective : families.map (fun C => census 1 1 (rowBit C))=[8,8,8,12,12,12,18] := by
  decide +kernel

end Ternary.Drongo
