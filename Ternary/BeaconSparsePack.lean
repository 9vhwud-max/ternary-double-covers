import Ternary.BeaconSparseFinal
import Ternary.BeaconSparseTable

/-! A fractional packing of planes with independent choices of the
    singleton direction. Residual capacity may use any certified floor. -/
namespace Ternary.BeaconSparse
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay Active.Refine.Foot Cascade RG Carrier
open scoped Classical
open AuroraDense
set_option maxHeartbeats 2000000
variable {n : Nat} {j k : Fin n} {L : List (Box (n+1))} {i : Fin (n+1)}

private theorem drop (i : Fin (n+1)) (x : Window n) (a : Cut) :
    shrink (extendAt x i a) i = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change (x.1,shrink (extendAt x.2 i a) i) = x
      rw [ih];rfl

structure Packet (n : Nat) where
  axis : Fin (n+1)
  row : Fin n
  col : Fin n
  diff : row ≠ col
  bid : Window n → Nat

variable (L) (g : Fin (n+1) → Window (n+1) → Nat)

def load (P : Packet n) (x : Window (n+1)) :=
  face P.col P.row P.bid (shrink x P.axis)

noncomputable def receipt (P : Packet n) :=
  census 1 1 (fun y => P.bid y * (face P.row P.col (base L P.axis g) y +
    bonus P.row P.col L P.axis g y))

private theorem transpose (P : Packet n) :
    census 1 1 (fun y => P.bid y * face P.row P.col (actual L P.axis g) y) =
      census 1 1 (fun x => gross L g x * load P x) := by
  unfold face
  rw [line_swap]
  have e (y) : allAt P.col (actual L P.axis g) y * allAt P.row P.bid y =
      allAt P.row P.bid y * allAt P.col (actual L P.axis g) y := Nat.mul_comm _ _
  simp only [e]
  rw [line_swap,← extend_sum (fun x => gross L g x * load P x) P.axis]
  simp only [actual,load,drop,face,sum4,sum3,Nat.add_mul]

variable {L}
theorem audited (h : Double L) (P : Packet n) :
    receipt L g P ≤ census 1 1 (fun x => gross L g x * load P x) := by
  rw [←transpose]
  exact census_mono 1 1 (fun y => Nat.mul_le_mul_left (P.bid y) (on_face P.axis g h P.diff y))

variable {r W : Nat} (A : Fin r → Packet n)

def spent (x : Window (n+1)) := sumI fun t => load (A t) x

noncomputable def collect (L : List (Box (n+1))) (g : Fin (n+1) → Window (n+1) → Nat)
    (A : Fin r → Packet n) (W : Nat) (s : Aurora.Selector n) :=
  sumI (fun t => receipt L g (A t)) + census 1 1 (fun x =>
    price (Aurora.floorAt L (s x) x) (Prism.seen g x) * (W-spent A x))

variable {g}

theorem pack (h : Double L) (ok : ∀ a x, g a x ≤ Prism.source L a x)
    (s : Aurora.Selector n) (fits : ∀ x, spent A x ≤ W) :
    collect L g A W s ≤ W*(114*(census 1 1 (dark L) + Prism.chosen g) +
      41*census 1 1 (residue L)) := by
  have e := sumI_mono fun t => audited g h (A t)
  rw [←census_sumI 1 1 (fun t x => gross L g x * load (A t) x)] at e
  simp only [sumI_mul] at e
  have pending (x : Window (n+1)) :
      gross L g x * spent A x +
      price (Aurora.floorAt L (s x) x) (Prism.seen g x) * (W-spent A x) ≤ W*gross L g x := by
    have ev : count L x % 4 + 2 * carry L x = 2 := carry_formula h x
    have u : price (Aurora.floorAt L (s x) x) (Prism.seen g x) ≤ gross L g x :=
      (pricing (s:=Prism.seen g x) (Aurora.forced h _ _) (by omega)).1
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ u) _) (by
      rw [←Nat.mul_add,Nat.add_sub_of_le (fits x),Nat.mul_comm];exact Nat.le_refl _)
  have d := census_mono 1 1 pending
  rw [census_add,census_mul] at d
  have t : gross L g = (fun x => 114*max (dark L x) (Prism.seen g x) + 41*residue L x) := by
    funext x;unfold gross price residue surplusMark dark;rw [Nat.sub_sub]
  have f : census 1 1 (gross L g) ≤
      114*(census 1 1 (dark L) + Prism.chosen g) + 41*census 1 1 (residue L) := by
    rw [t,census_add,census_mul,census_mul]
    have := Prism.unionWith h ok (dark L) (fun _ => Nat.le_refl _)
    omega
  exact Nat.le_trans (Nat.add_le_add_right e _) (Nat.le_trans d (Nat.mul_le_mul_left W f))

open Aurora

theorem packed_test (h : Double L) (w : Five L) (ok : ∀ a x, g a x ≤ Prism.source L a x)
    (s : Selector n) (pos : 0 < W) (fits : ∀ x, spent A x ≤ W)
    (paid : W*(72*4^(n+1) + 1368*Prism.chosen g) ≤
      12*collect L g A W s + W*((144*census 1 1 (Junction.large L) + 5*carryOver L))) :
    2^(n+1) < L.length := by
  have b := pack A h ok s fits
  have c : 72*4^(n+1) + 1368*Prism.chosen g ≤
      12*(114*(census 1 1 (dark L) + Prism.chosen g) + 41*census 1 1 (residue L)) +
      (144*census 1 1 (Junction.large L) + 5*carryOver L) := by
    apply Nat.le_of_mul_le_mul_left _ pos
    conv => rhs; rw [Nat.mul_add,Nat.mul_left_comm W 12]
    exact Nat.le_trans paid (Nat.add_le_add_right (Nat.mul_le_mul_left 12 b) _)
  have := Beacon.positiveLedger h w
  have := compulsory h
  unfold carryOver at c
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(n+1))
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega

end Ternary.BeaconSparse
