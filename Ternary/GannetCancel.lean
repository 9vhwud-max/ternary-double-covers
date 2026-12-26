import Ternary.GannetDebt

/-! Complete cancellation of every exceptional face. -/
namespace Ternary.Gannet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint
variable {d : Nat} {r : Point d} {m : Word Bool d} {b c : Box d}

variable {a : Item d} {L : List (Item d)} {i : Fin d}


def maskZ : (n : Nat) → (Word Bool n → Int) → Int
  | 0, f => f ()
  | n+1, f => maskZ n (fun m => f (false,m)) + maskZ n (fun m => f (true,m))

theorem maskZ_cast (f : Word Bool d → Nat) :
    maskZ d (fun m => (f m : Int)) = (maskSum d f : Int) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [maskZ,maskSum,ih (fun m => f (false,m)),ih (fun m => f (true,m)),Int.natCast_add]

theorem maskZ_const (d : Nat) (k : Int) :
    maskZ d (fun _ => k) = k*(↑(2^d : Nat) : Int) := by
  induction d with
  | zero => simp [maskZ]
  | succ d ih => simp only [maskZ,ih,Nat.pow_succ,Int.natCast_mul,←Int.mul_assoc]; omega

theorem maskZ_add (f g : Word Bool d → Int) :
    maskZ d (fun m => f m + g m) = maskZ d f + maskZ d g := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [maskZ,ih]; omega

theorem maskZ_scale (k : Int) (f : Word Bool d → Int) :
    maskZ d (fun m => k * f m) = k * maskZ d f := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [maskZ,ih,Int.mul_add]

theorem cancel (he : Root.agreement r b ≠ 0) :
    maskZ d (raw r b) = 0 := by
  induction d with
  | zero => exact False.elim (he rfl)
  | succ n ih =>
    rw [maskZ]
    change maskZ n (fun m => cell r.1 b.1 false * raw r.2 b.2 m) +
      maskZ n (fun m => cell r.1 b.1 true * raw r.2 b.2 m) = 0
    rw [maskZ_scale,maskZ_scale]
    by_cases e : b.1=.one r.1
    · have hc := structure_cell r.1 b.1
      rw [ite_eq_left e] at hc
      rw [hc.1,hc.2]; omega
    rw [Root.agreement,ite_eq_right e] at he
    simp [ih he]

end Ternary.Gannet
