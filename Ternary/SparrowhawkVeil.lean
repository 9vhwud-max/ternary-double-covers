import Ternary.SparrowhawkLabel

/-! A surviving probe can see no more pair positions than the box used to set its stars. -/
namespace Ternary.Sparrowhawk
open Lower Chart
set_option maxHeartbeats 2670000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot Sungrebe
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}
variable {b c : Box d}
open scoped Classical

theorem mask_step (s t : Side) (u : Cut)
    (h : overlap (if isPair s=1 then u else none) t%2≠0) :
    isPair t≤isPair s ∧ (isPair s=isPair t → admits none (lid s)=admits none (lid t)) := by
  cases u with
  | none => cases s <;> cases t <;> rename_i i j <;> revert h i j <;> decide
  | some a => cases s <;> cases t <;> rename_i i j <;> revert h a i j <;> decide

theorem forces (b c : Box d) (w : Window d) (h : vol (veil b w) c%2≠0) :
    pairs c≤pairs b ∧ (pairs b≤pairs c → Aligned (label b) (label c)) := by
  induction d with
  | zero => exact ⟨Nat.le_refl _,fun _ => trivial⟩
  | succ d ih =>
    simp only [veil,vol] at h
    rw [Nat.mul_mod] at h
    have h1 : overlap (if isPair b.1=1 then w.1 else none) c.1%2≠0 :=
      fun hz => h (by rw [hz];simp)
    have h2 : vol (veil b.2 w.2) c.2%2≠0 := fun hz => h (by rw [hz];simp)
    obtain ⟨ha,hb⟩ := mask_step _ _ _ h1
    obtain ⟨hc,hd⟩ := ih _ _ _ h2
    simp only [pairs]
    exact ⟨by omega,fun he => ⟨hb (by omega),hd (by omega)⟩⟩

theorem peel_step (s t : Side) (u : Cut) (h : lid s=lid t) :
    overlap u t = (if isPair s=1 then 1 else overlap u s) *
      overlap (if isPair s=1 then u else none) t := by
  cases u with
  | none => cases s <;> cases t <;> rename_i i j <;> revert h i j <;> decide
  | some a => cases s <;> cases t <;> rename_i i j <;> revert h a i j <;> decide

theorem match_total (h : label b=label c) (w : Window d) :
    vol w c = factor b w * vol (veil b w) c := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hs : lid b.1=lid c.1 := congrArg (fun e : Sheet (d+1) => e.1) h
    have ht : label b.2=label c.2 := congrArg (fun e : Sheet (d+1) => e.2) h
    change overlap w.1 c.1 * vol w.2 c.2 = _
    rw [peel_step _ _ _ hs,ih ht]
    simp only [factor,veil,vol]
    ac_rfl

end Ternary.Sparrowhawk
