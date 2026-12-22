import Ternary.FlarePool
namespace Ternary.FlareAtom
open Lower Chart DawnMix EmberPattern FlarePick SupportCode
set_option maxHeartbeats 2100000
variable {d : Nat} {A S M : List (Box (d+3))}

def tariff (S : List (Box (d+3))) (f : Box (d+3) → Nat) :=
  total S fun r => f r * pairs (tail r)
def tailBill (S : List (Box (d+3))) :=
  tariff S (fun r => cheap (first r) (second r) (third r))
def sideBill (S : List (Box (d+3))) :=
  tariff S (fun r => singles (first r) (second r) (third r))

theorem halfCount (r : Box d) :
    2*census 1 1 (fun x => vol x r / 2 % 2) = 2^d*pairs r := by
  have e (x : Window d) : fuel (vol x r) = oddHit x r + vol x r/2%2 := by
    have v : vol x r = 0 ∨ ∃ j, vol x r = 2^j := by
      induction d with
      | zero => exact Or.inr ⟨0,rfl⟩
      | succ d ih =>
        have a : overlap x.1 r.1 = 0 ∨ overlap x.1 r.1 = 1 ∨ overlap x.1 r.1 = 2 := by
          generalize x.1 = y;generalize r.1 = s
          cases y with
          | none => cases s with
            | one i | omitOne i => revert i;decide
          | some t => cases s with
            | one i | omitOne i => revert t i;decide
        rw [vol]
        rcases ih r.2 x.2 with q|⟨j,q⟩
        · exact Or.inl (by rw [q,Nat.mul_zero])
        rw [q]
        rcases a with u|u|u
        · exact Or.inl (by rw [u,Nat.zero_mul])
        · exact Or.inr ⟨j,by rw [u,Nat.one_mul]⟩
        exact Or.inr ⟨j+1,by rw [u,Nat.pow_succ,Nat.mul_comm]⟩
    unfold fuel oddHit
    rcases v with v|⟨j,v⟩
    · rw [v];decide
    rw [v]
    rcases j with _|_|j
    · decide
    · decide
    rw [Nat.pow_add,Nat.mul_comm]
    split <;> omega
  have a := fuelOne r
  rw [funext e,census_add,odd_count] at a
  rw [Nat.add_mul,Nat.mul_comm (pairs r)] at a
  omega

theorem collected (S : List (Box (d+3))) (f : Box (d+3) → Nat) :
    2*census 1 1 (fun x => total S (fun r => f r * (halves x r%2))) =
      2^d*tariff S f := by
  unfold tariff halves tailVol
  induction S with
  | nil => simp [census_const]
  | cons r S ih =>
    simp only [total_cons,census_add,census_mul]
    rw [Nat.mul_add,Nat.mul_left_comm 2,halfCount,ih,Nat.mul_add]
    ac_rfl

theorem highCount (S : List (Box (d+3))) :
    census 1 1 (coins S) = 2^d*DawnMix.cost S := by
  have a (x : Window d) : coins S x = total S (fun r => prefixSize r * (tailVol x r % 2)) := by
    unfold coins low
    induction S with
    | nil => rfl
    | cons r S ih =>
      have w : arr (r::S) first second third (fun r => tailVol x r % 2) =
        fun i j k => Flare.block (first r) (second r) (third r) (tailVol x r) i j k % 2 +
          arr S first second third (fun r => tailVol x r % 2) i j k := by
        funext i j k
        have hh (s : Side) (i : I) : s.hit i = 0 ∨ s.hit i = 1 := by
          cases s with
          | one a | omitOne a => revert i a;decide
        rcases hh (first r) i with v|v <;> rcases hh (second r) j with w|w <;>
          rcases hh (third r) k with y|y <;> simp [arr,Flare.block,v,w,y]
      rw [w,cubeAdd,ih,total_cons]
      exact congrArg (· + _) (Flare.oddBlock (first r) (second r) (third r) (tailVol x r))
  rw [funext a,DawnMix.price]
  clear a
  induction S with
  | nil => simp [census_const]
  | cons r S ih =>
    simp only [total_cons,census_add,census_mul]
    have t : census 1 1 (fun x => tailVol x r % 2) = 2^d := odd_count (tail r)
    rw [t,ih,Nat.mul_add,Nat.mul_comm (prefixSize r)]
    rfl

theorem global (h : Mixed (A++S) M) (p : Pairs A) :
    42*2^d ≤ 4*A.length + 6*plain M + 3*DawnMix.cost S + 3*tailBill S ∧
    90*2^d ≤ 6*A.length + 6*plain M + 4*alpha M + 9*DawnMix.cost S +
        3*tailBill S + 2*sideBill S := by
  have f : census 1 1 (bitLeft M) = 2^d*plain M := plainTotal M
  have j : census 1 1 (bitTax M) = 2^d*alpha M := taxTotal M
  have u : 2*census 1 1 (unitLeft S) = 2^d*tailBill S := collected S _
  have v : 2*census 1 1 (unitTax S) = 2^d*sideBill S := collected S _
  have g : census 1 1 (fun x => data x A) = 2^d*A.length := marksTotal A
  have a := census_mono 1 1 (fun x => (window h p x).1)
  have b := census_mono 1 1 (fun x => (window h p x).2)
  simp only [census_const,census_add,census_mul,f,j,g,highCount,show 1+3*1=2*2 by rfl,Nat.mul_pow] at a b
  constructor <;> apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d) <;> grind

end Ternary.FlareAtom
