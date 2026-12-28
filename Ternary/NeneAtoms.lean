import Ternary.NeneUnshared

/-! The two-letter projection of a single mask cannot fill six cells. -/
namespace Ternary.Nene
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
variable {P : List (Box 3)} {V : List (List (Box 3))}
open Fruitcrow

def atoms (M : List (Box d)) := M.map (fun b => [b])

theorem atom_panel (b : Box d) : Panel [b] := by
  intro i
  cases v : axis b i with
  | one a => exact .inr ⟨a,by simpa using v⟩
  | omitOne a =>
    left;intro c h;obtain rfl := List.mem_singleton.mp h
    rw [v];rfl

theorem marked_atoms (M : List (Box d)) (w : Window d) :
    total (atoms M) (fun P => firstBit P w)=total M (mark w) := by
  induction M with
  | nil => rfl
  | cons b M ih =>
    exact congrArg (fun n => mark w b+n) ih

theorem atom_cut (b : Box (d+1)) (z : Pattern d) (u : Cut) :
    sumAt z (cut (firstBit [b]) u)=
      shows u b.1*sumAt z (firstBit [b.2]) := by
  have t (w) : cut (firstBit [b]) u w=shows u b.1*firstBit [b.2] w :=
    peel b u w
  rw [funext t]
  rcases show shows u b.1=0 ∨ shows u b.1=1 by unfold shows;omega with h|h
  · simp [h,sum_unit]
  simp [h]

def capacity : {d : Nat} → Pattern d → Nat
  | 0, _ => 1
  | _+1, z => if z.1 then 2*capacity z.2 else capacity z.2

theorem atom_price (b : Box d) (z : Pattern d) :
    sumAt z (firstBit [b]) ≤ capacity z := by
  induction d with
  | zero => exact digit [b] ()
  | succ d ih =>
    have q := ih b.2 z.2
    have f := faces b.1
    simp only [Greylag.four] at f
    rw [sumAt,capacity]
    simp only [atom_cut]
    split
    · rw [←Nat.add_mul,←Nat.add_mul]
      exact Nat.mul_le_mul (by omega) q
    have k : shows none b.1≤1 := by unfold shows;omega
    exact Nat.le_trans (Nat.mul_le_mul k q) (by rw [Nat.one_mul];exact Nat.le_refl _)

end Ternary.Nene
