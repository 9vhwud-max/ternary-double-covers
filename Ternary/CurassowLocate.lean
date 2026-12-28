import Ternary.CurassowBroad

/-! Every lost half-unit in a partial-double panel has an earlier source and a later open slot. -/
namespace Ternary.Curassow
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird

theorem star_single {v} (k : Single L v) : cut (bit L) none=bit (crop (some v) L) := by
  rw [singleton_row k]
  funext w
  have y := single_sum k none w
  rw [(by decide : ∀ v, overlap none (.one v)=1) v,Nat.one_mul] at y
  exact congrArg high y

theorem star_pair (k : DoubleSide L) : cut (bit L) none=firstBit (Row L) := by
  change cut (sheet L high) none=sheet (Row L) low
  rw [free k,high_shift]

theorem locate (h : Panel A) (p : Twice A) {t : Nat} (e : fires (bit A) t) :
    Middle A t := by
  induction d generalizing t with
  | zero => simp [fires] at e
  | succ d ih =>
    cases t with
    | zero => rw [fires,quiet h p] at e;contradiction
    | succ t =>
      have letter (v) (u : fires (bit (crop (some v) A)) t) : Middle A (t+1) :=
        under_middle (crop_row _ _) (ih (panel_sub h (crop_row _ _)) (project_twice p v) u)
      rw [fires] at e
      obtain ⟨u,s⟩ := e
      cases u with
      | some v =>
        have a : cut (bit A) (some v)=bit (crop (some v) A) := fixed A high v
        rw [a] at s;exact letter v s
      | none =>
        rcases fork h with q|⟨v,q⟩
        · rw [star_pair q] at s
          obtain ⟨j,k,g,y,f,b⟩ := low_pair (panel_sub h (fun _ m => m)) s
          exact ⟨0,j.succ,k.succ,Nat.zero_lt_succ _,by simp [g],by simp;omega,
            broad_star (even p) q f,broad_star (even p) q b⟩
        rw [star_single q] at s;exact letter v s

end Ternary.Curassow
