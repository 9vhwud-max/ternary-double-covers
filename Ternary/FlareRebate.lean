import Ternary.Flare
/-! Refund the whole prefix volume of the masks by pricing planes.
The remaining charge will be covered by the actual ordinary overlap graph. -/
namespace Ternary.FlareAtom
open Lower Chart DawnMix EmberPattern FlarePick SupportCode
set_option maxHeartbeats 2200000
variable {d : Nat} {A S M : List (Box (d+3))}

def rate (s t u : Side) := 24-3*(size s*size t*size u)
def receipt (V : List Atom) := total V fun r => rate (a r) (b r) (c r) * (wt r%2)

theorem splitPrice (V : List Atom) :
    receipt V = 12*num V + 3*planeSum V a b c wt := by
  induction V with
  | nil => rfl
  | cons r V ih =>
    simp only [receipt,planeSum,planeBill,num,left,total_cons] at ih ⊢
    rcases Flare.sizes (a r) with x|x <;> rcases Flare.sizes (b r) with y|y <;>
      rcases Flare.sizes (c r) with z|z <;>
      simp [FlarePick.r,rate,cheap,x,y,z] at * <;> omega

theorem pointPriceBound (F : Array3) : receipt (points F) = 21*num (points F) := by
  have y (i : I) : size (.one i) = 1 := by revert i;decide
  simp [num,left,receipt,pointSum,rate,a,b,c,wt,cheap,y,cube,tri,Nat.mul_add]

theorem addition (P Q : List Atom) : receipt (P++Q) = receipt P + receipt Q := by
  simp [receipt,total]

theorem credit (h : Mixed (A++S) M) (p : Pairs A) (x : Window d) :
    222 ≤ 16*data x A + 2*receipt (pack M (tailVol x)) +
      2*receipt (pack S (halves x)) + 21*coins S x := by
  obtain ⟨u,v,w,r⟩ := broad (tailVol x) p
  let P := pack A (tailVol x)
  let Q := pack M (tailVol x) ++ paid S x
  have g : 222 ≤ 16*marked P wt + 2*receipt Q + 21*cube (reds (field P)) := by
    rw [splitPrice]
    by_cases e : ∀ i j k, low S x i j k % 2 = 0
    · have t : fits P Q a b c wt := fills h x e
      have y := (spot u v w t).1
      have := (prices u v w t).1
      have := (prices v w u (turn t)).1
      have := (prices w u v (turn (turn t))).1
      change 21 ≤ 2*marked P wt + 3*num Q at y
      unfold planeSum;omega
    have k := missing h p x e
    have l : 8 ≤ cube (reds (field P)) := by
      unfold P;rw [(transport A _).1];exact k.1
    by_cases e : cube (reds (field P)) ≤ 11
    · have f : 3 ≤ num Q ∧ 9 ≤ bill Q := smallCost (A:=P) (M:=Q) (m:=wt)
        u v w (correctedField h x) e
      omega
    omega
  unfold P Q paid at g
  rw [r,addition,addition,pointPriceBound] at g
  have := amortize h x
  unfold data;omega

def refund (S : List (Box (d+3))) :=
  tariff S (fun r => rate (first r) (second r) (third r))

theorem ordinary (S : List (Box (d+3))) :
    2*census 1 1 (fun x => receipt (pack S (halves x))) = 2^d*refund S := by
  simpa only [receipt,pack,total,List.map_map,Function.comp_def,wt,a,b,c,refund] using
    collected S (fun r => rate (first r) (second r) (third r))

theorem surplus (M : List (Box (d+3))) :
    census 1 1 (fun x => receipt (pack M (tailVol x))) + 3*(2^d*DawnMix.cost M) =
      24*(2^d*M.length) := by
  rw [DawnMix.price]
  induction M with
  | nil => simp [receipt,pack,census_const]
  | cons r M ih =>
    have h : census 1 1 (fun x => tailVol x r % 2) = 2^d := odd_count (tail r)
    have q : rate (first r) (second r) (third r) + 3*(size r.1*size r.2.1*size r.2.2.1) = 24 := by
      unfold rate first second third
      rcases Flare.sizes r.1 with x|x <;> rcases Flare.sizes r.2.1 with y|y <;>
        rcases Flare.sizes r.2.2.1 with z|z <;> rw [x,y,z] <;> decide
    have t := congrArg (· * 2^d) q
    simp only [receipt,pack,List.map_cons,total_cons,List.length_cons,a,b,c,wt,
      census_add,census_mul,h] at ih ⊢
    grind

theorem settlement (h : Mixed (A++S) M) (p : Pairs A) :
    222*2^d + 6*DawnMix.cost M ≤
      16*A.length + 48*M.length + refund S + 21*DawnMix.cost S := by
  have a := census_mono 1 1 (credit h p)
  have g : census 1 1 (fun x => data x A) = 2^d*A.length := marksTotal A
  simp only [census_const,census_add,census_mul,g,ordinary,highCount,show 1+3*1=2*2 by rfl,Nat.mul_pow] at a
  have := surplus M
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  grind
end Ternary.FlareAtom
