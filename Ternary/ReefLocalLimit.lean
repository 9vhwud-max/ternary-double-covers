import Ternary.ReefLocalShade

/-! Bounding the resulting palette independently of the number of keys at height h. -/
namespace Ternary.ReefLocal
open Cycle Lift
set_option maxHeartbeats 9850000
set_option maxRecDepth 9856

open ForkBoard (Floor tensor)
open ForkSeat (Seat)
open GrovePath (Entry Sound Move)
open GroveStage (Short Aligned)
open GroveBulk (Portal)
open BraidLine (attach)
open BraidSites (Small combine)
open BraidPly (Family more expand)
open BraidHold (tree)
variable {k F A N h i j t d a b u v w : Nat} {X Y : Family}
open BraidDeep (Meter goes Rise Decoder Sync)
variable {S : Meter X} {T : Meter Y} {x y z : X.board.Key}
open BraidCover (Cert Limits)
open BraidSplit (Band Trace)
variable {a' b' d' : Nat} {l r : Y.board.Key}
open BraidLoop (Ready)
open BraidPlan (Via)
variable {l' r' : Y.board.Key}
open BraidSupply (connect)
open ReefSlots (Same)
theorem block (p : t<F) (q : u<N) : t+F*u<F*N := by
  have v := Nat.mul_le_mul_left F (Nat.succ_le_of_lt q)
  rw [Nat.mul_succ] at v
  omega

theorem limit (p : 0<k) (q : 0<F) (u : 0<N) (h : Nat) (S : Meter X)
    (x : X.board.Key) : shade k F N h S x<N*(k*F)^h := by
  have e : N*(k*F)^h=F^h*(k^h*N) := by rw [Nat.mul_pow]; ac_rfl
  rw [e]
  exact block (Nat.mod_lt _ (Nat.pow_pos q))
    (block (Nat.mod_lt _ (Nat.pow_pos p)) (Nat.mod_lt _ u))

theorem separate (s : Cert k F N h S) (p : 0<k) (q : 0<F)
    (m : goes X x z) (n : goes X y z) (e : shade k F N h S x=shade k F N h S y) :
    x=y := by
  obtain ⟨f,b,c⟩ := pieces p q e
  obtain ⟨l,r⟩ := ReefMove.exactReads s m n f b
  exact s.read _ _ _ m n l r c

end Ternary.ReefLocal
