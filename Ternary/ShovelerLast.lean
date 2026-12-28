import Ternary.ShovelerScan

/-! Appending the leading pair at the far end of the order. -/
namespace Ternary.Shoveler
open Lower Chart
set_option maxHeartbeats 2630000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Bulbul DawnMix
open scoped Classical
variable {d : Nat} {A M : List (Box (d+1))} {B P : List (Box (d+2))}
variable {T : Cut → Prop} {y : Cut} {w : Window d}
open Dovekie
def sn {α : Type} : {n : Nat} → Word α n → α → Word α (n+1)
  | 0, _, a => (a,())
  | _+1, w, a => (w.1,sn w.2 a)

theorem finish {α : Type} (w : Word α (d+1)) : ∃ (x : Word α d) (a : α), w=sn x a := by
  induction d with
  | zero => exact ⟨(),w.1,rfl⟩
  | succ d ih =>
    obtain ⟨x,a,e⟩ := ih w.2
    exact ⟨(w.1,x),a,Prod.ext rfl e⟩

theorem sn_vol (w : Window d) (b : Box d) (u : Cut) (a : Side) :
    vol (sn w u) (sn b a) = vol w b * overlap u a := by
  induction d with
  | zero => change overlap u a * 1 = 1 * overlap u a;omega
  | succ d ih =>
    change overlap w.1 b.1 * vol (sn w.2 u) (sn b.2 a) =
      overlap w.1 b.1 * vol w.2 b.2 * overlap u a
    rw [ih,Nat.mul_assoc]

theorem sn_pair {b : Box d} (p : AllPair b) (i : Fin 3) :
    AllPair (sn b (.omitOne i)) := by
  induction d with
  | zero => trivial
  | succ d ih =>
    obtain ⟨t,j,h⟩ := Greenshank.pure_tail p
    change AllPair (d:=d+2) (b.1,sn b.2 (.omitOne i))
    rw [h];simp only [AllPair]
    exact ih t

end Ternary.Shoveler
