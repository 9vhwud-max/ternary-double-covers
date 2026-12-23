import Ternary.Quartz

/-! Slack in a dyadic tangent for a list of pair boxes. Use
integral units throughout; a common mark costs 32 units. -/
namespace Ternary.Ray
open Lower Chart DawnMix CometCore HaloAxis KiteFace SupportCode Beacon CometInd
open Active Active.Refine.Foot.Offset.Carrier
open NovaDistance
set_option maxHeartbeats 3400000
variable {d : Nat} {A : List (Box d)}

def Pairs (A : List (Box d)) := ∀ i, ∀ b ∈ A, ∃ v, axis b i=.omitOne v

theorem equality {b c : Box d} (p : ∀ i, ∃ v, axis b i=.omitOne v)
    (q : ∀ i, ∃ v, axis c i=.omitOne v) : 2^dist b c * jointSize b c=2^d := by
  induction d with
  | zero => rfl
  | succ n ih =>
    have t := ih (b:=b.2) (c:=c.2) (fun i => p i.succ) (fun i => q i.succ)
    obtain ⟨v,u⟩ := p 0
    obtain ⟨w,j⟩ := q 0
    change b.1=.omitOne v at u
    change c.1=.omitOne w at j
    have k : 2^(if b.1=c.1 then 0 else 1)*overlapSize b.1 c.1 = 2 := by
      rw [u,j];clear u j;revert v w;decide
    rw [show dist b c = (if b.1=c.1 then 0 else 1)+dist b.2 c.2 from rfl,
      together,Nat.pow_add,Nat.pow_succ,← t]
    exact (show _ = 2^dist b.2 c.2 * jointSize b.2 c.2 *
      (2^(if b.1=c.1 then 0 else 1)*overlapSize b.1 c.1) by ac_rfl).trans (by rw [k])

def slack (b c : Box d) :=
  96*jointSize b c + 2*2^d - 32*(dist b c * jointSize b c)

theorem tight (b c : Box d) :
    slack b c + 32*(dist b c * jointSize b c)=96*jointSize b c+2*2^d := by
  have t := Nat.mul_le_mul_right (jointSize b c) (Quartz.tangent 3 (dist b c))
  have y := pairDiscount b c
  change (16*dist b c)*_ ≤ (48+_)*_ at t
  rw [Nat.add_mul,Nat.mul_assoc] at t
  unfold slack;omega

theorem jointCap (b c : Box d) : 32*jointSize b c ≤ 2*2^d + slack b c := by
  have t := tight b c
  have q := pairDiscount b c
  by_cases u : dist b c ≤ 2
  · have w := Nat.mul_le_mul_right (jointSize b c) u;omega
  by_cases v : dist b c=3
  · rw [v] at t q;omega
  have k := Nat.pow_le_pow_right (by decide : 0<2) (show 4 ≤ dist b c by omega)
  have e := Nat.mul_le_mul_right (jointSize b c) k;omega

private theorem geometric (r : Nat) : 6*2^r ≤ r*2^r+32 := by
  by_cases e : r < 6
  · exact (show ∀ n : Fin 6, 6*2^n.val ≤ n.val*2^n.val+32 by decide) ⟨r,e⟩
  have := Nat.mul_le_mul_right (2^r) (show 6 ≤ r by omega);omega

theorem lowerPair {b c : Box d} (q : 2^dist b c * jointSize b c=2^d) :
    6*2^d ≤ 2^d*dist b c + 32*jointSize b c := by
  have t := Nat.mul_le_mul_right (jointSize b c) (geometric (dist b c))
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc (dist b c),q,Nat.mul_comm (dist b c)] at t
  exact t

private theorem large (r : Nat) (p : 7 ≤ r) : 32*r ≤ 96+2^r := by
  induction r with
  | zero => omega
  | succ n ih =>
    by_cases u : n < 7
    · rw [show n=6 by omega];decide
    specialize ih (by omega)
    have t := Nat.pow_le_pow_right (by decide : 0<2) (show 7 ≤ n by omega)
    rw [Nat.pow_succ];omega

theorem upperPair {b c : Box d} (q : 2^dist b c * jointSize b c=2^d)
    {r : Nat} (l : dist b c ≤ r) :
    2^d*dist b c + 32*jointSize b c ≤ 6*2^d+(r+1)*slack b c := by
  have t := tight b c
  have z := Nat.mul_le_mul_right (slack b c) (Nat.succ_le_succ l)
  change (dist b c+1)*slack b c ≤ (r+1)*slack b c at z
  by_cases h : 7 ≤ dist b c
  · have v := Nat.mul_le_mul_right (jointSize b c) (large _ h)
    rw [Nat.add_mul,Nat.mul_assoc,q] at v
    have a : 2^d ≤ slack b c := by omega
    have k := Nat.mul_le_mul_right (jointSize b c)
      (Nat.pow_le_pow_right (by decide : 0<2) h)
    have w := Nat.mul_le_mul l a
    rw [Nat.add_mul r 1,Nat.one_mul,Nat.mul_comm _ (dist b c)];omega
  have e : dist b c=0 ∨ dist b c=1 ∨ dist b c=2 ∨ dist b c=3 ∨
      dist b c=4 ∨ dist b c=5 ∨ dist b c=6 := by omega
  rcases e with e|e|e|e|e|e|e <;> rw [e] at q t z ⊢ <;> omega

end Ternary.Ray
