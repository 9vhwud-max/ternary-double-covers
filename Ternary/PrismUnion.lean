import Ternary.PrismBudget

namespace Ternary.Prism
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay
open scoped Classical
set_option maxHeartbeats 4000000

variable {d : Nat} {L : List (Box d)}
variable (g : Fin d → Window d → Nat)

noncomputable def ask (i : Fin d) (x : Window d) :=
  if axis x i = none then 0 else g i (put x i none)

noncomputable def seen (x : Window d) := if 0 < sumI (fun i => ask g i x) then 1 else 0

def chosen := sumI (fun i => census 1 1 (g i))

variable (L : List (Box d))

noncomputable def misses (i : Fin d) (x : Window d) := ask g i x * (1 - dark L x)

variable {L g}

private theorem missBound (h : Double L) (ok : ∀ i x, g i x ≤ source L i x)
    (i : Fin d) (x : Window d) :
    allAt i (misses g L i) x ≤ allAt i (g i) x := by
  have z (u) : put (put x i u) i none = put x i none := put_twice _ _ _ _
  simp only [allAt,sum4,sum3,misses,ask,axis_put_self,ite_true,Option.some_ne_none,ite_false,
    Nat.zero_mul,Nat.zero_add,z]
  have p := ok i (put x i none)
  unfold source at p
  split at p
  · rename_i a
    have q : Quiet L i x := fun j n s => a.2.2.2 j n (by rwa [axis_put_other _ _ _ _ n])
    have o := a.2.2.1
    rw [field_self] at o
    have k := twoHeavy h o q a.2.1
    have t (w : Window d) : dark L w ≤ 1 := by unfold dark;split <;> decide
    have := t (put x i (some 0))
    have := t (put x i (some 1))
    have := t (put x i (some 2))
    simp only [sum3] at k
    rcases (by omega : g i (put x i none) = 0 ∨ g i (put x i none) = 1) with a|a <;>
      simp only [a,Nat.zero_mul,Nat.one_mul] <;> omega
  rw [Nat.eq_zero_of_le_zero p]
  simp

/-- Take the union with any certified heavy set, without counting a target twice. -/
theorem unionWith (h : Double L) (ok : ∀ i x, g i x ≤ source L i x)
    (E : Window d → Nat) (valid : ∀ x, E x ≤ dark L x) :
    census 1 1 (fun x => max (E x) (seen g x)) ≤ census 1 1 (dark L) + chosen g := by
  have occ (x : Window d) : max (E x) (seen g x) ≤ dark L x + sumI (fun i => misses g L i x) := by
    have := valid x
    have a : dark L x = 0 ∨ dark L x = 1 := by unfold dark;split <;> simp
    unfold seen
    rcases a with u|u
    · simp only [misses,u,Nat.sub_zero,Nat.mul_one];split <;> omega
    rw [u];split <;> omega
  have cost (i) : census 1 1 (misses g L i) ≤ census 1 1 (g i) := by
    have k := census_mono 1 1 (missBound h ok i)
    rw [average,average] at k
    omega
  have a := census_mono 1 1 occ
  rw [census_add,census_sumI] at a
  exact Nat.le_trans a (Nat.add_le_add_left (sumI_mono cost) _)

/-- Count each light target in the union at least once as a miss. -/
theorem union (h : Double L) (ok : ∀ i x, g i x ≤ source L i x) :
    census 1 1 (seen g) ≤ census 1 1 (dark L) + chosen g := by
  simpa using unionWith h ok (fun _ => 0) (fun _ => Nat.zero_le _)

theorem unionPay (h : Double L) (w : Five L) (ok : ∀ i x, g i x ≤ source L i x)
    (budget : 12*4^d + 210*chosen g ≤ 210*census 1 1 (seen g) +
      77*census 1 1 (residue L) + 12*census 1 1 (Junction.large L)) :
    census 1 1 (Junction.bill L) ≤ 54*census 1 1 (dark L) + 21*census 1 1 (residue L) := by
  have := union h ok
  have := Vault.prism_dark h w
  omega

theorem unionClose (h : Double L) (w : Five L) (ok : ∀ i x, g i x ≤ source L i x)
    (budget : 2*4^d + 35*chosen g ≤ 35*census 1 1 (seen g)) : 2^d < L.length :=
  close h w (unionPay h w ok (by omega))

end Ternary.Prism
