import Ternary.NunbirdLedger

/-! Every broad high bit incurs strict losses in the ledger. -/
namespace Ternary.Nunbird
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
variable {s : Pattern d}

theorem wide_test {r : Pattern 3} (h : fits P r) (p : Twice P)
    (l : 3≤P.length) (v : 2≤width r) :
    Ledger (bit P) (P.length-1) True := by
  have k : width r≤3 := by
    obtain ⟨x,y,z,⟨⟩⟩ := r
    cases x <;> cases y <;> cases z <;> decide
  rcases show width r=2 ∨ width r=3 by omega with w|w
  · obtain ⟨a,b,c,d⟩ := rank_two h p w
    have z := short_price p l (by omega)
    rw [ite_eq_right (by omega)] at z
    refine ⟨0,P.length-2,1,0,by omega,by omega,by omega,by omega,by omega,?_⟩
    exact fun _ => ⟨by omega,fun _ => by omega⟩
  obtain ⟨a,b,c,d⟩ := rank_three h p w
  have z := short_price p l d
  have q : twos (bit P)<6*(P.length-2) := by split at z <;> omega
  refine ⟨0,0,P.length-2,1,by omega,by omega,by omega,by omega,by omega,?_⟩
  intro _
  exact ⟨by omega,fun u => by omega⟩

end Ternary.Nunbird
