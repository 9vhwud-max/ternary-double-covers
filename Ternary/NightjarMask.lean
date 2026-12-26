import Ternary.NightjarLocal

/-! Boolean sums, Hamming weight and flipping a single probe. -/
namespace Ternary.Nightjar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i : Fin d}
variable {a : Item d} {L : List (Item d)} {α : Type}

theorem flat (v d : Nat) : maskSum d (fun _ => v) = v * 2^d := by
  induction d with
  | zero => simp [maskSum]
  | succ d ih => simp only [maskSum,ih,Nat.pow_succ,Nat.mul_add,Nat.mul_two]

theorem grow (v : Nat) (f : Word Bool d → Nat) :
    maskSum d (fun m => v*f m) = v*maskSum d f := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [maskSum,ih,Nat.mul_add]

theorem mass_pop (d : Nat) :
    2 * maskSum d (@pop d) = d * 2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [maskSum]
    change 2 * (maskSum d (@pop d) + maskSum d (fun m => pop m + 1)) = _
    rw [mask_add,flat,Nat.pow_succ,← Nat.mul_assoc d.succ,Nat.succ_mul d,← ih]
    omega

theorem recast (A : List α) (f : Word Bool d → α → Nat) (w : Word Bool d → Nat) :
    maskSum d (fun m => w m * total A (f m)) =
    total A (fun a => maskSum d (fun m => w m * f m a)) := by
  induction A with
  | nil => simp
  | cons a A ih => simp only [total_cons,Nat.mul_add,mask_add,ih]

theorem across (f : Word Bool d → Fin d → Nat) :
    maskSum d (fun m => sumI (f m)) = sumI (fun i => maskSum d (fun m => f m i)) := by
  suffices g : ∀ (n k : Nat) (f : Word Bool n → Fin k → Nat),
      maskSum n (fun m => sumI (f m)) = sumI (fun i => maskSum n (fun m => f m i)) from
    g d d f
  intro n k f
  induction n with
  | zero => rfl
  | succ n ih => rw [maskSum,ih,ih,← sumI_add];rfl

theorem mirror (f : Word Bool d → Nat) (i : Fin d) :
    maskSum d (fun m => f (other m i)) = maskSum d f := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rw [maskSum,maskSum];exact Nat.add_comm _ _
    | succ j =>
      rw [maskSum,maskSum]
      exact congr (congrArg Nat.add (ih (fun m => f (false,m)) j))
        (ih (fun m => f (true,m)) j)

end Ternary.Nightjar
