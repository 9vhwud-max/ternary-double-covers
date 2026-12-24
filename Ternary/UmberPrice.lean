import Ternary.ThornSupport
import Ternary.SpruceFix

/-! The exact minimum grade, lifted against the three unconditional bills. -/
namespace Ternary.Umber
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill Yarrow Larch
set_option maxHeartbeats 24000000
set_option maxRecDepth 4096

variable {L : List (Box 5)}

/-- Charge the first-three, low-rank, and rank-two bills simultaneously. -/
theorem fees (h : Double L) :
    2106 ≤ 48*L.length+15*C L 0+14*C L 1+6*C L 2 ∧
    1118 ≤ 24*L.length+13*C L 0+10*C L 1+6*C L 2+2*C L 3 ∧
    672 ≤ 16*L.length+C L 2 := by
  have := five_exact.2 L h
  by_cases m : L.length=41
  · obtain ⟨a,b,c,t,_,_⟩ := Thorn.minimum_ranks h m
    rw [m,a,b,c,t]; decide +kernel
  have := (layers5 h).2.1
  have := Spruce.basic h
  omega

def firstFee (k : Nat) := [63,62,54,48,48,48].getD k 48

def first : Quote 5 :=
  ⟨firstFee,2106,fun L h => by
    rw [sum5]
    change 2106 ≤ 63*C L 0+62*C L 1+54*C L 2+48*C L 3+48*C L 4+48*C L 5
    have := size5 L; have := (fees h).1
    omega⟩

def secondFee (k : Nat) := [37,34,30,26,24,24].getD k 24

def second : Quote 5 :=
  ⟨secondFee,1118,fun L h => by
    rw [sum5]
    change 1118 ≤ 37*C L 0+34*C L 1+30*C L 2+26*C L 3+24*C L 4+24*C L 5
    have := size5 L; have := (fees h).2.1
    omega⟩

def thirdFee (k : Nat) := if k=2 then 17 else 16

def third : Quote 5 :=
  ⟨thirdFee,672,fun L h => by
    rw [sum5]
    change 672 ≤ 16*C L 0+16*C L 1+17*C L 2+16*C L 3+16*C L 4+16*C L 5
    have := size5 L; have := (fees h).2.2
    omega⟩

theorem lifted {A : List (Box 6)} (h : Double A) :
    18954 ≤ 189*C A 0+218*C A 1+232*C A 2+234*C A 3+240*C A 4+264*C A 5+288*C A 6 ∧
    10062 ≤ 111*C A 0+122*C A 1+128*C A 2+129*C A 3+128*C A 4+132*C A 5+144*C A 6 ∧
    6048 ≤ 48*C A 0+56*C A 1+66*C A 2+75*C A 3+80*C A 4+88*C A 5+96*C A 6 := by
  have p := first.lift.valid A h
  have q := second.lift.valid A h
  have r := third.lift.valid A h
  rw [sum6] at p q r
  change 37908 ≤ 378*C A 0+436*C A 1+464*C A 2+468*C A 3+480*C A 4+528*C A 5+576*C A 6 at p
  change 20124 ≤ 222*C A 0+244*C A 1+256*C A 2+258*C A 3+256*C A 4+264*C A 5+288*C A 6 at q
  change 12096 ≤ 96*C A 0+112*C A 1+132*C A 2+150*C A 3+160*C A 4+176*C A 5+192*C A 6 at r
  omega

end Ternary.Umber
