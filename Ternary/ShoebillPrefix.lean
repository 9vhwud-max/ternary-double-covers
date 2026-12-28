import Ternary.ShoebillColumn

/-! The price of a restricted low signal on singleton columns. -/
namespace Ternary.Shoebill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}
open Bustard
variable {G : List (List (Box (d+1)))} {u v : Fin d}
open Bowerbird
variable {α : Type} {S : List α} {f : α → Signal d} {g : α → Signal (d+1)}

def front (d : Nat) : (k : Nat) → (Fin (d+k) → Nat) → Nat
  | 0, _ => 0
  | k+1, f => f 0+front d k (fun j => f j.succ)

def rest (d : Nat) : (k : Nat) → Signal (d+k) → Signal d
  | 0, f => f
  | k+1, f => rest d k (cut f none)

theorem rest_off (d k) : rest d k (fun _ => 0)=(fun _ => 0) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem front_order {k : Nat} {f g : Fin (d+k) → Nat} (q : ∀ i, f i≤g i) :
    front d k f≤front d k g := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [front,front];exact Nat.add_le_add (q _) (ih (fun i => q i.succ))

theorem head_low {v} (t : Single L v) : cut (firstBit L) none=firstBit (Row L) := by
  rw [low_child,still_crop t]
  have y := (by decide : ∀ x, shows none (.one x)=1) v
  rw [ite_eq_left y]

theorem head_cost {v} (t : Single L v) : save (firstBit L)=save (firstBit (Row L)) := by
  change save (sheet L low)=save (sheet (Row L) low)
  conv => lhs;rw [save,single t low rfl]
  omega

theorem narrow (p : Panel L) (q : ¬DoubleSide L) :
    wide L 0=0 ∧ variesAt L 0=0 ∧ ∃ v, Single L v := by
  obtain ⟨v,t⟩ := (fork p).resolve_left q
  rw [wide,pin,ite_eq_right (show ¬PairsAt L 0 from q),variesAt,ite_eq_right (single_fixed t)]
  exact ⟨rfl,rfl,v,t⟩

end Ternary.Shoebill
