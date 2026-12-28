import Ternary.RailbirdProduct

/-! A binary partition, odd on every window. -/
namespace Ternary.Railbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear

def unitPair : List (Box 1) := [(.one 0,()),(.omitOne 0,())]

def cells : (k : Nat) → List (Box k)
  | 0 => [()]
  | k+1 => product unitPair (cells k)

theorem cell_count (k : Nat) : (cells k).length=2^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [cells,length_product,ih,Nat.pow_succ,Nat.mul_comm];rfl

theorem partition (x : Point d) : tally (cells d) x=1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨v,y⟩ := x
    have a : tally unitPair (v,())=1 := (by decide : ∀ v, tally unitPair (v,())=1) v
    rw [cells]
    change tally (product unitPair (cells d)) (stack (d:=1) (v,()) y)=1
    exact (point_product unitPair (cells d) (v,()) y).trans (by rw [a,ih])

theorem odd_partition (x : Window d) : total (cells d) (vol x)%2=1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨v,y⟩ := x
    have a : total unitPair (vol (v,()))%2=1 := by
      cases v with
      | none => decide
      | some a => exact (by decide : ∀ v, total unitPair (vol (some v,()))%2=1) a
    rw [cells]
    change total (product unitPair (cells d)) (vol (stack (d:=1) (v,()) y))%2=1
    exact (congrArg (fun n => n%2) (trace_product unitPair (cells d) (v,()) y)).trans (by
      dsimp only;rw [Nat.mul_mod,a,ih])

theorem high_odd {m n : Nat} (e : m%2=0) (u : n%2=1) :
    m*n/2%2=m/2%2 := by
  obtain ⟨a,rfl⟩ := Nat.dvd_of_mod_eq_zero e
  rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide),Nat.mul_div_cancel_left _ (by decide),
    Nat.mul_mod,u,Nat.mul_one,Nat.mod_mod]

end Ternary.Railbird
