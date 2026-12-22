import Ternary.IrisDistPrice

/-! Separated and nearby pairs: exponential growth requires many distinct
conflict supports among the near pairs, not just repetitions of one pattern. -/
namespace Ternary.IrisDist
open Lower Chart DawnMix EmberPattern SupportCode Beacon HaloClip
open Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 2600000
variable {d : Nat} {A M : List (Box (d+3))}

def sizeOfMask : {d : Nat} → Mask d → Nat
  | 0, _ => 0
  | _+1, w => if w.1 then sizeOfMask w.2 + 1 else sizeOfMask w.2

/-- Number of subsets of an s-set of size strictly less than h. -/
def ball : Nat → Nat → Nat
  | 0, h => if h=0 then 0 else 1
  | s+1, h => ball s h + ball s (h-1)

def cheap (h : Nat) (_b : Box d) (w : Mask d) := if sizeOfMask w < h then 1 else 0

theorem cardBall (b : Box d) (h : Nat) :
    menu b (cheap h b) = ball (d-pairs b) h := by
  induction d generalizing h with
  | zero =>
    cases h <;> rfl
  | succ d ih =>
    have t : (fun w : Mask d => cheap h b (true,w)) = cheap (h-1) b.2 := by
      funext w
      simp only [cheap,sizeOfMask,ite_true]
      split <;> split <;> omega
    have f : (fun w : Mask d => cheap h b (false,w)) = cheap h b.2 := rfl
    rw [menu,t,f,ih,ih,pairs]
    have := pairs_le b.2
    cases b.1
    · rw [show d+1-pairs b.2=d-pairs b.2+1 by omega,ball]
    · simp

def Near (L : List (Box d)) (r : Nat) (b c : Box d) :=
  b ∈ L ∧ c ∈ L ∧ dist b c < r ∧ 0 < jointSize b c

noncomputable def record (L : List (Box d)) (r : Nat) (b : Box d) (w : Mask d) :=
  if ∃ c, Near L r b c ∧ profile b c = w then 1 else 0

noncomputable def diversity (L : List (Box d)) (r : Nat) :=
  priceSum L (record L r)

private theorem zero {L : List (Box d)} {r : Nat} {g : Box d → Mask d → Nat}
    (p : ∀ b c, Near L r b c → g b (profile b c) = 1) :
    bill L g 1 r = 54*2^d * priceSum L g + rate d r * L.length^2 := by
  have v : total L (fun b => total L (residue g 1 r b)) ≤ total L (fun _ => 0) := by
    apply total_le;intro b hb
    have z := total_le L (residue g 1 r b) (fun _ => 0) (by
      intro c hc
      unfold residue
      split
      · next a =>
        rw [p b c ⟨hb,hc,a⟩,Nat.mul_one,Nat.sub_eq_zero_of_le (positive b c),Nat.zero_mul]
        exact Nat.le_refl _
      · exact Nat.le_refl _)
    simpa [total_const] using z
  rw [total_const,Nat.zero_mul] at v
  simp only [bill,Nat.eq_zero_of_le_zero v,Nat.add_zero,Nat.one_mul]

theorem diversityBound (h : Mixed A M) (r : Nat) :
    overlapMass A M ≤ 54*2^d * diversity (projected A M) r + rate d r * (A.length+M.length)^2 := by
  let L := projected A M
  have u := upper h (record L r) 1 r
  have v : ∀ b c, Near L r b c → record L r b (profile b c) = 1 := by
    intro b c hc
    unfold record
    rw [ite_eq_left ⟨c,hc,rfl⟩]
  rw [zero v,Nat.one_mul] at u
  simpa only [L,projected,List.length_map,List.length_append,diversity] using u

def volume (L : List (Box d)) (h : Nat) := total L (fun b => ball (d-pairs b) h)

theorem blocked (h : Mixed A M) (r t : Nat)
    (p : ∀ b c, Near (projected A M) r b c → sizeOfMask (profile b c) < t) :
    overlapMass A M ≤ 54*2^d * volume (projected A M) t + rate d r * (A.length+M.length)^2 := by
  have u := upper h (cheap t) 1 r
  have v : ∀ b c, Near (projected A M) r b c → cheap t b (profile b c) = 1 := by
    intro b c hc;exact ite_eq_left (p b c hc)
  rw [zero v,Nat.one_mul] at u
  simpa only [projected,List.length_map,List.length_append,priceSum,volume,cardBall] using u

theorem witness (lo : Floor (d+2)) (h : Mixed A M) (k r t : Nat) (pos : 0 < k)
    (short : (12*k+4)*(A.length+M.length) ≤ (12*k+3)*2^(d+3))
    (gap : 2*(256*k)^(d/(4*k+1))*
      (54*2^d * volume (projected A M) t + rate d r * (A.length+M.length)^2)
      < (256*k+1)^(d/(4*k+1))*(A.length+M.length)^2) :
    ∃ b c, Near (projected A M) r b c ∧ t ≤ sizeOfMask (profile b c) := by
  apply Classical.byContradiction
  intro bad
  have z := blocked h r t (fun b c w => Nat.lt_of_not_ge (fun q => bad ⟨b,c,w,q⟩))
  have l := HaloTilt.concentration lo h k pos short
  exact Nat.not_lt_of_ge (Nat.le_trans l (Nat.mul_le_mul_left _ z)) gap

end Ternary.IrisDist
