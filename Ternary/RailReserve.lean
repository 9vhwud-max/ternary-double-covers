import Ternary.RailSumThree

/-! Double-count the same 48 incidences: a fourth rank of at least 26. -/
namespace Ternary.Rail
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit

variable {A : List (Box 6)} {i j k l r s : Fin 6}

/-- Dues at three-sets and available income at four-sets. -/
theorem account {x y p q : Nat} (a : 32 ≤ x+y) (b : 8≤y)
    (c : 3*x ≤ 4*p) (d : 4*y ≤ 5*q) (e : (p+q)%2=0) : 26≤p+q := by
  omega

def billPure (A : List (Box 6)) (i j k l r s : Fin 6) :=
  ticket A i j k l+ticket A i j l k+ticket A i k l j+ticket A j k l i+
  ticket A i j r s+ticket A i j s r+ticket A i r s j+ticket A j r s i+
  ticket A k l r s+ticket A k l s r+ticket A k r s l+ticket A l r s k

def billMix (A : List (Box 6)) (i j k l r s : Fin 6) :=
  ticket A i j k r+ticket A i j r k+ticket A j k r i+ticket A i j k s+
  ticket A i j s k+ticket A i k s j+ticket A i j l r+ticket A i j r l+
  ticket A i l r j+ticket A i j l s+ticket A i j s l+ticket A j l s i+
  ticket A i k l r+ticket A i l r k+ticket A k l r i+ticket A i k l s+
  ticket A i k s l+ticket A k l s i+ticket A i k s r+ticket A i r s k+
  ticket A k r s i+ticket A i l r s+ticket A i r s l+ticket A l r s i+
  ticket A j k l r+ticket A j k r l+ticket A k l r j+ticket A j k l s+
  ticket A j l s k+ticket A k l s j+ticket A j k r s+ticket A j r s k+
  ticket A k r s j+ticket A j l s r+ticket A j r s l+ticket A l r s j

def stockPure (A : List (Box 6)) (i j k l r s : Fin 6) :=
  quad A i j k l+quad A i j r s+quad A k l r s

def stockMix (A : List (Box 6)) (i j k l r s : Fin 6) :=
  quad A i j k r+quad A i j k s+quad A i j l r+quad A i j l s+
  quad A i k l r+quad A i k l s+quad A i k r s+quad A i l r s+
  quad A j k l r+quad A j k l s+quad A j k r s+quad A j l r s

set_option maxHeartbeats 3800000 in
theorem Plan.needs (H : Plan A i j k l r s) :
    32≤billPure A i j k l r s + billMix A i j k l r s := by
  have f := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add H.need_ijk H.need_ijl)
      (Nat.add_le_add H.need_ijr H.need_ijs)) (Nat.add_le_add (Nat.add_le_add H.need_ikl H.need_iks)
      (Nat.add_le_add H.need_ilr H.need_irs))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add H.need_jkl H.need_jkr)
      (Nat.add_le_add H.need_jls H.need_jrs)) (Nat.add_le_add (Nat.add_le_add H.need_klr H.need_kls)
      (Nat.add_le_add H.need_krs H.need_lrs))))
  unfold billPure billMix; omega

set_option maxHeartbeats 2800000 in
theorem Plan.missing (H : Plan A i j k l r s) : 8≤billMix A i j k l r s := by
  have f := (Nat.add_le_add (Nat.add_le_add H.need_iks H.need_ilr)
      (Nat.add_le_add H.need_jkr H.need_jls))
  unfold billMix; omega

theorem Plan.pure (H : Plan A i j k l r s) :
    3*billPure A i j k l r s ≤ 4*stockPure A i j k l r s := by
  have f := (Nat.add_le_add H.pay_ijkl (Nat.add_le_add H.pay_ijrs H.pay_klrs))
  unfold billPure stockPure; omega

set_option maxHeartbeats 4200000 in
theorem Plan.mixed (H : Plan A i j k l r s) :
    4*billMix A i j k l r s ≤ 5*stockMix A i j k l r s := by
  have f := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add H.pay_ijkr (Nat.add_le_add H.pay_ijks H.pay_ijlr)) (Nat.add_le_add H.pay_ijls (Nat.add_le_add H.pay_iklr H.pay_ikls))) (Nat.add_le_add (Nat.add_le_add H.pay_ikrs (Nat.add_le_add H.pay_ilrs H.pay_jklr)) (Nat.add_le_add H.pay_jkls (Nat.add_le_add H.pay_jkrs H.pay_jlrs))))
  unfold billMix stockMix; omega

theorem Plan.reserve (H : Plan A i j k l r s) : 26≤C A 4 := by
  have e : C A 4=stockPure A i j k l r s + stockMix A i j k l r s := by
    rw [rank4 H.toLayout]; unfold stockPure stockMix; omega
  rw [e]
  apply account H.needs H.missing H.pure H.mixed
  rw [←e]; exact H.even4

end Ternary.Rail
