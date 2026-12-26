import Ternary.OwletLeaves

/-! Every two unit packets cost one actual excess occurrence. -/
namespace Ternary.Owlet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}

theorem eq_total {A : List α} {f g : α → Nat} (e : ∀ a ∈ A, f a = g a) :
    total A f = total A g := by
  exact Nat.le_antisymm (total_le _ _ _ (fun a z => Nat.le_of_eq (e a z)))
    (total_le _ _ _ (fun a z => Nat.le_of_eq (e a z).symm))

def penny (r : Point d) (m : Word Bool d) (a : Item d) :=
  if bid r m a = 1 then 1 else 0

def smallAt (L : List (Item d)) (r : Point d) (m : Word Bool d) :=
  total L (penny r m)

def thin (L : List (Item d)) (r : Point d) := maskSum d (smallAt L r)

def ordinaryAt (L : List (Item d)) (r : Point d) (m : Word Bool d) :=
  total L (fun a => if a.2 then 0 else pos (bid r m a))

def ord (L : List (Item d)) :=
  total L (fun a => if a.2 then 0 else 1)

theorem rev_at (h : Punctured L r) (m : Word Bool d) :
    revenue L r m = if pop m % 2 = 0 then 0 else 4 := by
  have e : zsum L (fun a => (money r m a : Int)) = zsum L (bid r m) := by
    apply z_eq
    intro a z
    rw [money,ite_eq_left (h.clean a z),Int.toNat_of_nonneg (legal h m z).1]
  rw [zsum_cast,sum_four h] at e
  unfold revenue
  split <;> split at e <;> omega

theorem small_price (k : 2 ≤ d) (h : Punctured L r) (m : Word Bool d) :
    revenue L r m + smallAt L r m = 2 * headways L r m := by
  rw [revenue,smallAt,headways,← total_plus,← total_scale]
  apply eq_total
  intro a z
  have t := legal h m z
  have v := at_most_two k h m z
  rw [money,ite_eq_left (h.clean a z)]
  unfold penny pos;split <;> split <;> omega

theorem paid_small (h : Punctured L r) (m : Word Bool d) :
    4 * flag (Paid L r m) ≤ smallAt L r m := by
  by_cases e : Paid L r m
  · have t : revenue L r m ≤ smallAt L r m := by
      apply total_le
      intro a z
      have v := legal h m z
      have w := e.2 a z
      rw [money,ite_eq_left (h.clean a z)]
      unfold penny;split <;> omega
    rw [rev_at h,e.1,ite_eq_right (by decide : (1:Nat) ≠ 0)] at t
    rw [show flag (Paid L r m) = 1 from ite_eq_left e]
    exact t
  simp [flag,e]

theorem small_total (k : 2 ≤ d) (h : Punctured L r) :
    2 * 2^d + thin L r = 2 * L.length := by
  have v := revenue_total h.full r
  have e (m : Word Bool d) : revenue (tip r :: L) r m = revenue L r m := by
    rw [revenue,total_cons,money]
    simp only [tip,dot_match,ite_eq_right (by omega : d ≠ 0),Nat.zero_add];rfl
  rw [funext e] at v
  have t := congrArg (maskSum d) (funext (small_price k h))
  have p : priceSum L r = L.length := by
    rw [priceSum,← Nat.one_mul L.length,← total_const]
    apply eq_total
    intro a z
    rw [copies,h.clean a z]
  rw [mask_add,v,grow,budget,p] at t
  exact t

end Ternary.Owlet
