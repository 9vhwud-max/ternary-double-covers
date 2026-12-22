import Ternary.IrisDist
import Ternary.HaloScale

/-! Apply the conflict budget to projections of an actual mixed cover. -/
namespace Ternary.IrisDist
open Lower Chart DawnMix EmberPattern SupportCode Beacon HaloClip
open Active.Refine.Foot.Offset.Carrier
set_option maxHeartbeats 2800000
variable {d P : Nat} {A M : List (Box (d+3))}

private theorem drop {L : List (Box (d+1))} (h : cap L P) :
    cap (L.map (fun b => b.2)) (3*P) := by
  intro x
  have a (b : Box (d+1)) : hit b.2 x ≤ size b.1 * hit b.2 x := by
    have q : 1 ≤ size b.1 := by cases b.1 with
      | one i | omitOne i => revert i;decide
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (hit b.2 x) q
  have k := total_le L _ _ (fun b _ => a b)
  rw [←priceFace L (fun b => hit b x)] at k
  have e (i : I) : total (face i L) (fun c => hit c x) ≤ P := by
    change tally (face i L) x ≤ P
    rw [faceMass];exact h _
  apply Nat.le_trans _ (show tri (fun i => total (face i L) (fun c => hit c x)) ≤ 3*P by
    have := e 0;have := e 1;have := e 2;simp only [tri];omega)
  simpa [tally,total,Function.comp_def] using k

def projected (A M : List (Box (d+3))) := (A++M).map tail

theorem tailCapacity (h : Mixed A M) : cap (projected A M) 54 := by
  have p : cap (A++M) 2 := by
    intro x; rw [Cycle.count_join];have := h x;omega
  have t := drop (drop (drop p))
  rw [List.map_map,List.map_map] at t
  exact t

def priceSum (L : List (Box d)) (g : Box d → Mask d → Nat) :=
  total L (fun b => menu b (g b))

def charged (L : List (Box d)) (g : Box d → Mask d → Nat) :=
  total L (fun b => total L (fun c => multiplier b c * jointSize b c * g b (profile b c)))

theorem capacity (h : Mixed A M) (g : Box d → Mask d → Nat) :
    charged (projected A M) g ≤ 54*2^d*priceSum (projected A M) g := by
  unfold charged priceSum
  rw [←total_scale]
  apply total_le;intro b _
  exact distribution (tailCapacity h) b (g b)

/-- Charge only live, near pairs whose conflict mask is not bought in full. -/
def residue (g : Box d → Mask d → Nat) (K r : Nat) (b c : Box d) :=
  if dist b c < r ∧ 0 < jointSize b c then
    (K - multiplier b c * g b (profile b c)) * 2^(d-dist b c)
  else 0

def rate (d r : Nat) := if d<r then 0 else 2^(d-r)

theorem distBound (b c : Box d) : dist b c ≤ d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [show dist b c = (if b.1=c.1 then 0 else 1) + dist b.2 c.2 by rfl]
    have := ih b.2 c.2
    split <;> omega

def bill (L : List (Box d)) (g : Box d → Mask d → Nat) (K r : Nat) :=
  54*2^d * priceSum L g +
  total L (fun b => total L (residue g K r b)) + K*rate d r*L.length^2

theorem separated {r : Nat} (b c : Box d) (a : r ≤ dist b c) :
    jointSize b c ≤ 2^(d-r) := by
  have p := Nat.mul_le_mul_right (jointSize b c)
    (Nat.pow_le_pow_right (show 0 < (2:Nat) by decide) a)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos r)
  rw [←Nat.pow_add]
  exact Nat.le_trans (Nat.le_trans p (pairDiscount b c)) (Nat.pow_le_pow_right (by decide) (by omega))

theorem pair (g : Box d → Mask d → Nat) (K r : Nat) (b c : Box d) :
    K*jointSize b c ≤ multiplier b c * jointSize b c * g b (profile b c) +
      residue g K r b c + K*rate d r := by
  by_cases a : r ≤ dist b c
  · rw [rate,ite_eq_right (show ¬ d < r by have := distBound b c;omega)]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (separated b c a)) (Nat.le_add_left _ _)
  by_cases u : 0 < jointSize b c
  · rw [residue,ite_eq_left ⟨by omega,u⟩]
    have := Nat.mul_le_mul_left (K-multiplier b c*g b (profile b c)) (separated b c (Nat.le_refl _))
    have := Nat.mul_le_mul_right (jointSize b c)
      (show K ≤ multiplier b c*g b (profile b c) + (K-multiplier b c*g b (profile b c)) by omega)
    grind
  simp [show jointSize b c = 0 by omega]

theorem upper (h : Mixed A M) (g : Box d → Mask d → Nat) (K r : Nat) :
    K*overlapMass A M ≤ bill (projected A M) g K r := by
  let L := projected A M
  have p := total_le L _ _ (fun b _ => total_le L _ _ (fun c _ => pair g K r b c))
  simp only [total_plus,total_scale,total_const] at p
  have c : charged L g ≤ 54*2^d*priceSum L g := capacity h g
  unfold charged at c
  change K * total L (fun b => total L (jointSize b)) ≤ bill L g K r
  rw [bill,Nat.pow_two,Nat.mul_assoc K (rate d r)]
  omega

theorem coverage (lo : Floor (d+2)) (h : Mixed A M)
    (g : Box d → Mask d → Nat) (K r : Nat)
    (p : bill (projected A M) g K r < K*((A.length+M.length)^2+3*d)) :
    8*2^d ≤ A.length+M.length := by
  apply sparse lo h
  rw [←Nat.pow_two]
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (upper h g K r) p)

theorem necessary (lo : Floor (d+2)) (h : Mixed A M)
    (g : Box d → Mask d → Nat) (K r k : Nat) (pos : 0 < k)
    (short : (12*k+4)*(A.length+M.length) ≤ (12*k+3)*2^(d+3)) :
    K*((256*k+1)^(d/(4*k+1))*(A.length+M.length)^2) ≤
      2*(256*k)^(d/(4*k+1))*bill (projected A M) g K r := by
  have q := Nat.mul_le_mul_left K (HaloTilt.concentration lo h k pos short)
  rw [Nat.mul_left_comm K _ (overlapMass A M)] at q
  exact Nat.le_trans q (Nat.mul_le_mul_left _ (upper h g K r))

end Ternary.IrisDist
