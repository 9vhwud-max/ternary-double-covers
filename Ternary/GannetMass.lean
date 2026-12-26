import Ternary.GannetCancel

/-! The regular mass is independent of the root. -/
namespace Ternary.Gannet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint
variable {d : Nat} {r : Point d} {m : Word Bool d} {b c : Box d}

variable {a : Item d} {L : List (Item d)} {i : Fin d}


theorem paid (r : Point d) (a : Item d) :
    (maskSum d (fun m => money r m a) : Int) = maskZ d (fun m => bid r m a) := by
  rw [←maskZ_cast]
  by_cases e : Root.agreement r a.1=0
  · simp only [money,ite_eq_left e,Int.toNat_of_nonneg (clean_bid e _)]
  simp only [money,ite_eq_right e,Int.natCast_zero,maskZ_const,Int.zero_mul,bid]
  rw [maskZ_scale,cancel e,Int.mul_zero]

theorem paid_all (L : List (Item d)) (r : Point d) :
    (maskSum d (revenue L r) : Int) = maskZ d (fun m => zsum L (bid r m)) := by
  unfold revenue
  induction L with
  | nil => simp [zsum,maskZ_const]
  | cons a L ih =>
    simp only [total_cons,mask_add,Int.natCast_add,zsum_cons,maskZ_add,paid,ih]

theorem revenue_total (h : Covers L) (r : Point d) :
    maskSum d (revenue L r) = 2*2^d := by
  have ht := paid_all L r
  simp only [bid_total h,maskZ_const] at ht
  omega

end Ternary.Gannet
