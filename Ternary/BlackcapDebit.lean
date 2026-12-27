import Ternary.BlackcapPrice

/-! The page price and its uniform pointwise estimate beyond eight words. -/
namespace Ternary.Blackcap
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {p i j k m h : Nat}
open Auk Eider

def joinPage (A B : Map2) : Map2 := fun x y => (A x y+B x y)/2
def shade2 (A : Map2) : Map2 := fun x y => A x y%2
def tie (A B : Map2) : Map2 := fun x y => bit (A x y) (B x y)

/-- A corner with both transverse parity lines nonzero. -/
def forkBit (P G : Map2) (x y : Ink) : Nat :=
  bit (P x y) 0 * bit (horiz P x) 2 * bit (vert P y) 2 *
    bit (horiz G x) 2 * bit (vert G y) 2

def debit (m : Nat) (P G Z : Map2) (x y : Ink) : Nat :=
  fee (P x y) (horiz P x) (vert P y) (G x y) m (Z x y)
    (cheapVacant (bit (horiz P x) 2) (bit (vert P y) 2) (forkBit P G x y))

def pageFee (m : Nat) (A B : Map2) :=
  area (debit m (joinPage A B) (shade2 A) (tie A B))

theorem bit_cap (r s : Nat) : bit r s ≤ 1 := by unfold bit; split <;> decide
theorem fork_cap (P G : Map2) (x y : Ink) : forkBit P G x y ≤ 1 := by
  unfold forkBit bit
  repeat' first | split | decide

theorem join_flip (A B : Map2) : joinPage A B=joinPage B A := by
  funext x y
  exact congrArg (fun n => n/2) (Nat.add_comm _ _)

theorem page_flip {A B : Map2} (e : shade2 A=shade2 B) (m : Nat) :
    pageFee m A B=pageFee m B A := by
  have f : tie A B=tie B A := by
    funext x y; simp [tie,bit,eq_comm]
  rw [pageFee,pageFee,join_flip A,e,f]

theorem light_floor (a aa d h : Nat)
    (ha : a≤2) (hd : d≤a) (hh : h≤1) (he : aa=bit a 2) :
    base+311450*h ≤ lightFee 38321 a aa d h+116098+206323*h := by
  have : ∀ a aa d h : Fin 3, d.val≤a.val → h.val≤1 → aa.val=bit a.val 2 →
      base+311450*h.val ≤ lightFee 38321 a.val aa.val d.val h.val+116098+206323*h.val := by
    decide +kernel
  have hb : aa≤1 := he ▸ bit_cap a 2
  exact this ⟨a,by omega⟩ ⟨aa,by omega⟩ ⟨d,by omega⟩ ⟨h,by omega⟩ hd hh he

theorem heavy_floor (b bb h z : Nat)
    (hb : b≤2) (hh : h≤1) (he : bb=bit b 2) :
    base+311450*h ≤ heavyFee 0 b bb h z+116098+206323*h := by
  have : ∀ b h : Fin 3, h.val≤1 →
      base+311450*h.val ≤ heavyFee 0 b.val (bit b.val 2) h.val 0+116098+206323*h.val := by
    decide +kernel
  subst bb
  have ht := this ⟨b,by omega⟩ ⟨h,by omega⟩ hh
  simpa [heavyFee] using ht

theorem positive_floor (p i j h m z : Nat) (hh : h≤1) (hm : 9≤m) :
    base+311450*h ≤ positiveFee p i j h m z+116098+206323*h := by
  have lo : thin m i j=38321 := by
    simp [thin,lowFilter,show m≠4 by omega,show m≠5 by omega,
      show m≠2 by omega,show m≠3 by omega]
  have hi : thick m i j=0 := by
    simp [thick,highFilter,show m≠4 by omega,show m≠5 by omega,show m≠6 by omega]
  have cap (x : Nat) : bit x 3≤x%2 := by unfold bit; split <;> omega
  unfold positiveFee
  rw [lo,hi]
  simp only [ite_self]
  split
  · apply light_floor _ _ _ _ (by omega) (Nat.add_le_add (cap i) (cap j)) hh
    exact (show ∀ a b : Fin 2, a.val*b.val=bit (a.val+b.val) 2 by decide)
      ⟨i%2,by omega⟩ ⟨j%2,by omega⟩
  · apply heavy_floor _ _ _ _ (by omega) hh
    exact (show ∀ a b : Fin 2, (1-a.val)*(1-b.val)=bit (2-(a.val+b.val)) 2 by decide)
      ⟨i%2,by omega⟩ ⟨j%2,by omega⟩

theorem debit_floor {P G : Map2} (hm : 9≤m) (Z : Map2) (x y : Ink)
    (hh : G x y ≤ 1) (hz : P x y=0 → G x y=0) :
    149496*P x y+base ≤ debit m P G Z x y+116098+206323*G x y+264302*forkBit P G x y := by
  unfold debit fee
  split
  · rename_i hp
    have a := bit_cap (horiz P x) 2
    have b := bit_cap (vert P y) 2
    have c := Nat.mul_le_mul a b
    have d := fork_cap P G x y
    rw [hz hp]; unfold cheapVacant base; rw [Nat.mul_assoc 78750]; omega
  · have := positive_floor (P x y) (horiz P x) (vert P y) (G x y) m (Z x y) hh hm
    omega

end Ternary.Blackcap
