import Ternary.OleariaLimitRoof

/-! A cap on sublists starts with no unused positions. -/
namespace Ternary.OleariaLimit
open Cycle Lift
set_option maxHeartbeats 21340000
set_option maxRecDepth 21346

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
variable {a b t r j : Nat} {H J L : List (α → Bool)}
open NerineEvent NerineRegion NerineBudget
open OleariaFilter
open OleariaHold
open OleariaPins
open OleariaRetain
open OleariaIncrease
open OleariaMinimal
open OleariaDelete
open OleariaFull
open OleariaTrigger
open OleariaShift
theorem base (e : ∀ S, S.Sublist P → a*bill X S<4*u) : Roof u a X P [] := by
  intro S t J s
  have c : J=[] := s.eq_of_length (Nat.le_antisymm s.length_le (Nat.zero_le _))
  rw [c,List.append_nil]
  exact e S t

end Ternary.OleariaLimit
