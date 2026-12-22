import Ternary.FlareSmall
import Ternary.EmberJoint
/-! A joint carry bound for arbitrary exterior ordinary boxes.
All prefix hits of their low bits are summed before taking a quotient. -/
namespace Ternary.FlareAtom
open Lower Chart DawnMix EmberPattern FlarePick SupportCode
set_option maxHeartbeats 2200000
variable {d : Nat} {A S M : List (Box (d+3))}

def halves (x : Window d) (r : Box (d+3)) := tailVol x r / 2
def low (S : List (Box (d+3))) (x : Window d) :=
  arr S first second third (fun r => tailVol x r % 2)
def coins (S : List (Box (d+3))) (x : Window d) := cube (low S x)
def carry (S : List (Box (d+3))) (x : Window d) : Array3 :=
  fun i j k => low S x i j k / 2
def paid (S : List (Box (d+3))) (x : Window d) := pack S (halves x) ++ points (carry S x)

theorem decomposition (S : List (Box (d+3))) (x : Window d) (i j k : I) :
    tr S x i j k = 2*field (pack S (halves x)) i j k + low S x i j k := by
  rw [(transport S _).1]
  unfold tr arr low
  rw [arr,←total_scale,←total_plus]
  apply congrArg (total S);funext r
  rw [halves,Nat.mul_left_comm 2,←Nat.mul_add,Nat.div_add_mod]

theorem fills (h : Mixed (A++S) M) (x : Window d)
    (e : ∀ i j k, low S x i j k % 2 = 0) :
    fits (pack A (tailVol x)) (pack M (tailVol x) ++ paid S x) a b c wt := by
  intro i j k
  have t := rows h x i j k
  have f : tr (A++S) x i j k = tr A x i j k + tr S x i j k := by
    simp only [tr,arr,total,List.map_append,List.sum_append]
  change (tr (A++S) x i j k + 2*tr M x i j k)%4=2 at t
  rw [f,decomposition S] at t
  change (field _ i j k + 2*field _ i j k)%4=2
  rw [(transport A _).1,(join _ _).1,(transport M _).1,paid,(join _ _).1,exact]
  have := e i j k
  unfold tr at t
  simp only [carry];omega

theorem spend (S : List (Box (d+3))) (x : Window d) :
    2*num (points (carry S x)) ≤ coins S x ∧
    bill (points (carry S x)) = 3*num (points (carry S x)) := by
  have h := pointBill (carry S x)
  have a : 2*cube (carry S x) ≤ coins S x := by
    rw [←EmberLedger.scale,coins]
    apply monotone;intro i j k;unfold carry;omega
  omega

theorem missing (h : Mixed (A++S) M) (p : Pairs A) (x : Window d)
    (n : ¬∀ i j k, low S x i j k % 2 = 0) :
    8 ≤ cube (reds (tr A x)) ∧ 1 ≤ marked A (tailVol x) := by
  have r (i j k) : tr A x i j k % 2 = low S x i j k % 2 := by
    have t := (Flare.initial h p).2.2.2 x i j k
    change (tr A x i j k + (tr S x i j k + 2*tr M x i j k))%4=2 at t
    rw [decomposition S] at t;omega
  obtain ⟨i,j,k,v⟩ : ∃ i j k, tr A x i j k % 2 = 1 := by
    apply Classical.byContradiction;intro w
    apply n;intro i j k;rw [←r]
    have : tr A x i j k % 2 ≠ 1 := fun t => w ⟨i,j,k,t⟩;omega
  have wu : wide A first := fun b z => (p b z).1
  have wv : wide A second := fun b z => (p b z).2.1
  have ww : wide A third := fun b z => (p b z).2.2
  obtain ⟨l,y,z⟩ := evenLines (m:=tailVol x) wu wv ww
  exact ⟨minimum _ l y z i j k v,occupied v⟩

def bitLeft (L : List (Box (d+3))) (x : Window d) := left L first second third (tailVol x)
def bitTax (L : List (Box (d+3))) (x : Window d) := tax L first second third (tailVol x)
def unitLeft (L : List (Box (d+3))) (x : Window d) := left L first second third (halves x)
def unitTax (L : List (Box (d+3))) (x : Window d) := tax L first second third (halves x)

theorem correctedField (h : Mixed (A++S) M) (x : Window d) :
    corrected (field (pack A (tailVol x))) (field (pack M (tailVol x) ++ paid S x)) := by
  intro i j k
  have t := rows h x i j k
  have f : tr (A++S) x i j k = tr A x i j k + tr S x i j k := by
    simp only [tr,arr,total,List.map_append,List.sum_append]
  change (tr (A++S) x i j k + 2*tr M x i j k)%4=2 at t
  rw [f,decomposition S] at t
  rw [(transport A _).1,(join _ _).1,(transport M _).1,paid,(join _ _).1,exact]
  unfold tr at t
  simp only [carry];omega

theorem smallSupport (P : List Atom) (x : wide P a) (y : wide P b) (z : wide P c) :
    cube (reds (field P)) ≤ 8*marked P wt := by
  induction P with
  | nil => exact Nat.le_refl _
  | cons r P ih =>
    have g := ih (fun d e => x d (List.mem_cons_of_mem r e))
      (fun d e => y d (List.mem_cons_of_mem r e)) (fun d e => z d (List.mem_cons_of_mem r e))
    have f : cube (reds (field (r::P))) ≤
        cube (reds (Flare.block (a r) (b r) (c r) (wt r))) + cube (reds (field P)) := by
      rw [←cubeAdd];apply monotone;intro i j k
      simp only [reds,field,arr,total_cons,Flare.block]
      omega
    have j : cube (reds (Flare.block (a r) (b r) (c r) (wt r))) =
        8*(wt r % 2) := by
      have q := Flare.oddBlock (a r) (b r) (c r) (wt r)
      rw [x r List.mem_cons_self,y r List.mem_cons_self,z r List.mem_cons_self] at q
      exact q
    rw [marked,total_cons]
    unfold marked at g
    omega

theorem amortize (h : Mixed (A++S) M) (x : Window d) :
    2*num (points (carry S x)) + cube (reds (field (pack A (tailVol x)))) ≤ coins S x := by
  have a : 2*cube (carry S x) + cube (reds (field (pack A (tailVol x)))) ≤ coins S x := by
    rw [←EmberLedger.scale,←cubeAdd,coins]
    apply monotone;intro i j k
    have t := rows h x i j k
    have f : tr (A++S) x i j k = tr A x i j k + tr S x i j k := by
      simp only [tr,arr,total,List.map_append,List.sum_append]
    change (tr (A++S) x i j k + 2*tr M x i j k)%4=2 at t
    rw [f,decomposition S] at t
    unfold reds carry
    rw [(transport A _).1]
    unfold tr at t;omega
  have := (pointBill (carry S x)).1;omega

theorem recovery (P Q : List Atom) (x : wide P a) (y : wide P b) (z : wide P c)
    (t : corrected (field P) (field Q)) (k : 1 ≤ marked P wt) (v : 8 ≤ cube (reds (field P))) :
    42 ≤ 4*marked P wt + 6*num Q + 3*cube (reds (field P)) ∧
    90 ≤ 6*marked P wt + 6*num Q + 4*bill Q + 9*cube (reds (field P)) := by
  by_cases e : cube (reds (field P)) ≤ 11
  · have f : 3 ≤ num Q ∧ 9 ≤ bill Q := smallCost (M:=Q) (m:=wt) x y z t e
    omega
  have := smallSupport P x y z;omega

theorem window (h : Mixed (A++S) M) (p : Pairs A) (x : Window d) :
    42 ≤ 4*data x A + 6*bitLeft M x + 3*coins S x + 6*unitLeft S x ∧
    90 ≤ 6*data x A + 6*bitLeft M x + 4*bitTax M x + 9*coins S x +
        6*unitLeft S x + 4*unitTax S x := by
  unfold data bitLeft bitTax unitLeft unitTax
  by_cases e : ∀ i j k, low S x i j k % 2 = 0
  · obtain ⟨u,v,w,r⟩ := broad (tailVol x) p
    have t := fills h x e
    have y := (spot u v w t).1
    have z := combined u v w t
    change 21 ≤ 2*marked _ _ + 3*num _ at y
    change 45 ≤ 3*(marked _ _ + num _) + 2*bill _ at z
    have q := (join (pack M (tailVol x)) (paid S x)).2
    unfold paid at q y z
    have := (join (pack S (halves x)) (points (carry S x))).2
    have := (transport M (tailVol x)).2
    have := (transport S (halves x)).2
    have := spend S x
    omega
  obtain ⟨u,v,w,r⟩ := broad (tailVol x) p
  have t := correctedField h x
  have k := missing h p x e
  have l : 8 ≤ cube (reds (field (pack A (tailVol x)))) := by
    rw [(transport A _).1];exact k.1
  have z := recovery _ _ u v w t (by rw [r];exact k.2) l
  have q := (join (pack M (tailVol x)) (paid S x)).2
  unfold paid at q z
  have := (join (pack S (halves x)) (points (carry S x))).2
  have := (transport M (tailVol x)).2
  have := (transport S (halves x)).2
  have := (pointBill (carry S x)).2
  have := amortize h x
  omega

end Ternary.FlareAtom
