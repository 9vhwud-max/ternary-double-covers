import Ternary.NightjarMirror

/-! Sum the positive multiplicities and deduct one unit at every Boolean vertex. -/
namespace Ternary.Nightjar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i : Fin d}
variable {a : Item d} {L : List (Item d)} {α : Type}

def copies (r : Point d) (b : Box d) := 2^(Root.agreement r b - 1)
def priceSum (L : List (Item d)) (r : Point d) := total L (fun a => copies r a.1)

theorem incidence (r : Point d) (a : Item d) :
    maskSum d (fun m => pos (bid r m a)) = copies r a.1 := by
  have g (m) : pos (bid r m a) = pos (raw r a.1 m) := by
    unfold bid price pos
    split <;> split <;> split <;> omega
  simp only [g]
  exact (Gannet.count _ _).2

theorem budget (L : List (Item d)) (r : Point d) :
    maskSum d (headways L r) = priceSum L r := by
  change maskSum d (fun m => headways L r m) = _
  induction L with
  | nil => simp [headways,priceSum]
  | cons a L ih =>
    simp only [headways,priceSum,total_cons,mask_add,incidence] at *
    rw [ih]

theorem surplus (h : Covers L) (r : Point d) :
    maskSum d (gap L r) + 2^d = priceSum L r := by
  have t : headways L r = (fun m => gap L r m + 1) := by
    funext m
    have := head_ge h r m
    unfold gap; omega
  rw [← budget,t,mask_add,flat,Nat.one_mul]

theorem issued (h : Covers L) (r : Point d) :
    2^d ≤ (2*d+3)*maskSum d (gap L r) + 2*maskSum d (subsidy L r) := by
  have a := mask_mono (spend h r)
  have b := uniform_balance L r
  rw [mask_add,flat,mask_add,mask_add,mask_add,grow,grow,grow] at a
  have c : maskSum d (toll (gap L r)) ≤ d * maskSum d (gap L r) := by
    have e := shift (fun _ => 1) (gap L r)
    simp only [Nat.one_mul] at e
    rw [e,← grow]
    apply mask_mono
    intro m
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

end Ternary.Nightjar
