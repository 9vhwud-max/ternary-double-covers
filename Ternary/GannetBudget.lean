import Ternary.GannetTicket

/-! A quantitative price for interference at an arbitrary root. -/
namespace Ternary.Gannet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint
variable {d : Nat} {r : Point d} {m : Word Bool d} {b c : Box d}

variable {a : Item d} {L : List (Item d)} {i : Fin d}


def big (L : List (Item d)) (r : Point d) := total L (high r)

theorem accounts (L : List (Item d)) (r : Point d) :
    maskSum d (headcount L r) + maskSum d (tickets L r) + big L r = L.length := by
  unfold headcount tickets big
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [total_cons,mask_add,List.length_cons]
    have ht := exact_account r a
    omega

theorem mask_mono {f g : Word Bool d → Nat} (h : ∀ m, f m ≤ g m) :
    maskSum d f ≤ maskSum d g := by
  induction d with
  | zero => exact h ()
  | succ d ih =>
    rw [maskSum,maskSum]
    exact Nat.add_le_add (ih (fun m => h (false,m))) (ih (fun m => h (true,m)))

theorem mask_double (f : Word Bool d → Nat) :
    maskSum d (fun m => 2*f m) = 2*maskSum d f := by
  simp only [Nat.two_mul,mask_add]

/-- Only unresolved interference can pay for a shortfall, and it must
also pay for all occurrences with at least two free directions. -/
theorem interference (h : Covers L) (r : Point d) :
    2*2^d + 2*big L r ≤ 2*L.length + maskSum d (loss L r) := by
  have hm := mask_mono (f:=revenue L r)
    (g:=fun m => 2*headcount L r m + 2*tickets L r m + loss L r m)
    (ledger h r)
  rw [revenue_total h,mask_add,mask_add,mask_double,mask_double] at hm
  have := accounts L r
  omega

theorem protection (h : Covers L) (hp : Protected L r) :
    2^d + big L r ≤ L.length := by
  have hm := interference h r
  rw [funext (loss_zero hp),mask_zero] at hm
  omega

theorem mixed_bound {S M : List (Box d)} (h : DawnMix.Mixed S M) (r : Point d) :
    2*2^d + 2*big (tag S M) r ≤
      2*(S.length+M.length) + maskSum d (loss (tag S M) r) := by
  simpa only [tag_len] using interference (tag_covers h) r

theorem mixed_safe {S M : List (Box d)} (h : DawnMix.Mixed S M)
    (hp : Protected (tag S M) r) :
    2^d + big (tag S M) r ≤ S.length+M.length := by
  simpa only [tag_len] using protection (tag_covers h) hp

end Ternary.Gannet
