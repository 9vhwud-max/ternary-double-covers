import Ternary.IrisTrim
import Ternary.IrisLimit
import Ternary.IrisPointZero

/-! Coupling the upper and lower bounds. -/
namespace Ternary.IrisTrim
open Lower Chart DawnMix EmberPattern SupportCode Beacon HaloClip IrisDist
open Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 2800000
variable {d g : Nat} {A M W R N : List (Box (d+3))}

theorem inheritCap (h : Mixed A M) (t : Trim A M W R N g) : cap (projected W []) 54 := by
  intro x
  have z := tailCapacity h x
  have a := permTotal (t.perm.map tail) (fun b => hit b x)
  change tally (projected A M) x = tally ((W++R++N).map tail) x at a
  rw [a,List.map_append,List.map_append,Cycle.count_join,Cycle.count_join] at z
  rw [projected,List.append_nil];omega

theorem subsetUpper (h : Mixed A M) (p : Trim A M W R N g)
    (r : Nat) (fee : Box d → Mask d → Nat)
    (buy : ∀ b c, Near (projected W []) r b c → fee b (profile b c) = 1) :
    overlapMass W [] ≤ 54*2^d*priceSum (projected W []) fee + rate d r*W.length^2 := by
  let L := projected W []
  have z (b c : Box d) (u : b ∈ L) (v : c ∈ L) :
      jointSize b c ≤ multiplier b c*jointSize b c*fee b (profile b c) + rate d r := by
    by_cases a : r ≤ dist b c
    · rw [rate,ite_eq_right (show ¬ d < r by have := distBound b c;omega)]
      exact Nat.le_trans (separated b c a) (Nat.le_add_left _ _)
    by_cases y : 0 < jointSize b c
    · rw [buy b c ⟨u,v,by omega,y⟩,Nat.mul_one]
      exact Nat.le_trans (Nat.le_mul_of_pos_left _ (positive b c)) (Nat.le_add_right _ _)
    omega
  have a := total_le L _ _ (fun b hb => total_le L _ _ (fun c hc => z b c hb hc))
  simp only [total_plus,total_const] at a
  have b : charged L fee ≤ 54*2^d*priceSum L fee := by
    unfold charged priceSum
    rw [←total_scale]
    apply total_le;intro b _
    exact distribution (inheritCap h p) b (fee b)
  have e : L.length = W.length := by simp [L,projected]
  unfold charged at b
  change total L (fun b => total L (jointSize b)) ≤ 54*2^d*priceSum L fee+rate d r*W.length^2
  rw [←e,Nat.pow_two,←Nat.mul_assoc (rate d r)]
  omega

theorem many (lo : Floor (d+2)) (h : Mixed A M)
    (e : A.length+M.length+g=8*2^d) (p : Trim A M W R N g)
    (k r : Nat) (pos : 0<k) (loss : 8*2^d ≤ (8*k+4)*g) :
    (256*k+1)^(d/(4*k+1))*W.length^2 ≤ 2*(256*k)^(d/(4*k+1))*
      (54*2^d * diversity (projected W []) r + rate d r*W.length^2) := by
  apply Nat.le_trans (robust lo h e p k pos loss)
  apply Nat.mul_le_mul_left
  apply subsetUpper h p
  intro b c n
  unfold record;rw [ite_eq_left ⟨c,n,rfl⟩]

theorem survivingPair (lo : Floor (d+2)) (h : Mixed A M)
    (e : A.length+M.length+g=8*2^d) (p : Trim A M W R N g)
    (k r t : Nat) (pos : 0<k) (loss : 8*2^d ≤ (8*k+4)*g)
    (gap : 2*(256*k)^(d/(4*k+1))*
      (54*2^d * volume (projected W []) t + rate d r*W.length^2)
      < (256*k+1)^(d/(4*k+1))*W.length^2) :
    ∃ b c, Near (projected W []) r b c ∧ t ≤ sizeOfMask (profile b c) := by
  apply Classical.byContradiction
  intro bad
  have z := subsetUpper h p r (IrisDist.cheap t)
    (fun b c v => ite_eq_left (Nat.lt_of_not_ge fun u => bad ⟨b,c,v,u⟩))
  simp only [priceSum,cardBall] at z
  exact Nat.not_lt_of_ge (Nat.le_trans (robust lo h e p k pos loss) (Nat.mul_le_mul_left _ z)) gap

theorem byConflicts (lo : Floor (d+2)) (h : Mixed A M) (big : 10240 ≤ d)
    (f : Box d → Mask d → Nat) (K r : Nat)
    (budget : 10*(bill (projected A M) f K r + K) < K*(10*(A.length+M.length)^2+29*2^d)) :
    8*2^d ≤ A.length+M.length := by
  apply IrisDigits.full lo h big
  have a := upper h f K r
  apply Nat.lt_of_mul_lt_mul_left (a:=K)
  grind

open IrisPoint in
theorem bySupport (lo : Floor (d+2)) (h : Mixed A M) (big : 10240 ≤ d) (r : Nat)
    (budget : 10*(54*IrisPoint.allowance A M + 16*(3^r*close A M r) + 16*3^r) <
      16*3^r*(10*(A.length+M.length)^2+29*2^d)+10*(16*close A M r+waste A M)) :
    8*2^d ≤ A.length+M.length := by
  apply IrisDigits.full lo h big
  have a := refined h r
  apply Nat.lt_of_mul_lt_mul_left (a:=16*3^r)
  grind

end Ternary.IrisTrim
