import Ternary.OakTariff

/-! Two lifts leave a unique possible fringe; the matching surcharge excludes it. -/
namespace Ternary.Oak
open Lower Chart Joint Support Xylem Wren Mallow Nettle
open Active (Modular)
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

open Yarrow

def raiseFee (n : Nat) (f : Nat → Nat) (k : Nat) : Nat :=
    (n-k)*f k + 2*k*f (k-1)

def q5 := raiseFee 5 cost
def q6 := raiseFee 6 q5
def q7 := raiseFee 7 q6
def q8 := raiseFee 8 q7
def q9 := raiseFee 9 q8

theorem fee5 (L : List (Box 5)) (h : Modular L) :
    19530 ≤ total L (fun b => q5 (pairs b)) :=
  Mallow.lift cost 1302 fee4 h

theorem fee6 (L : List (Box 6)) (h : Modular L) :
    351540 ≤ total L (fun b => q6 (pairs b)) :=
  Mallow.lift q5 19530 fee5 h

theorem fee7 (L : List (Box 7)) (h : Modular L) :
    7382340 ≤ total L (fun b => q7 (pairs b)) :=
  Mallow.lift q6 351540 fee6 h

theorem fee8 (L : List (Box 8)) (h : Modular L) :
    177176160 ≤ total L (fun b => q8 (pairs b)) :=
  Mallow.lift q7 7382340 fee7 h

theorem fee9 (L : List (Box 9)) (h : Modular L) :
    4783756320 ≤ total L (fun b => q9 (pairs b)) :=
  Mallow.lift q8 177176160 fee8 h

theorem narrow {a b c t : Nat} (low : (a+2*b)%4=2)
    (h0 : 6 ≤ 3*a+2*b)
    (h1 : 54 ≤ 9*a+8*b+3*c)
    (h2 : 810 ≤ 45*a+50*b+36*c+18*t)
    (up : 13470*a+9340*b+5320*c+1944*t ≤ 115020) :
    a=0 ∧ b=3 ∧ c=10 ∧ t=17 := by
  have r : 8610*a+3940*b+1432*c ≤ 27540 := by omega
  have p : 12942*a+364*b ≤ 5292 := by omega
  have q : a=0 := by omega
  have e : b=3 ∨ b=5 := by omega
  rcases e with e|e
  · have : c=10 := by omega
    omega
  · have : c=5 := by omega
    omega

theorem fringe {L : List (Box 6)} (h : Modular L) (bad : L.length ≤ 75) :
    C L 0=0 ∧ C L 1=3 ∧ C L 2=10 ∧ C L 3=17 := by
  have price := fee6 L h
  have prev := Active.Modular.slice_price (b:=41) (fun _ => Nettle.five) h
  rw [sum6 L q6] at price
  rw [sum6 L (fun k => 5+1+k)] at prev
  have cost6 : 351540 ≤ 3810*C L 0 + 5060*C L 1 + 6200*C L 2 + 6696*C L 3 +
      5760*C L 4 + 2880*C L 5 + 0*C L 6 := price
  have sl : 738 ≤ 6*C L 0 + 7*C L 1 + 8*C L 2 + 9*C L 3 +
      10*C L 4 + 11*C L 5 + 12*C L 6 := prev
  have test (f : List Nat) : allWeight 6 (fun t => 50400*coeff f t) 0 ≤
      total L (fun b => Active.Modular.budget 6 (coeff f) (pairs b)) :=
    Active.Modular.layer (coeff f) h
  simp only [sum6 L (Active.Modular.budget 6 _)] at test
  apply narrow (Mallow.low h)
  · have hh : 50400 ≤ 25200*C L 0 + 16800*C L 1 + 0*C L 2 + 0*C L 3 +
        0*C L 4 + 0*C L 5 + 0*C L 6 := test [0,0,0,0,0,0,1]
    omega
  · have hh : 907200 ≤ 151200*C L 0 + 134400*C L 1 + 50400*C L 2 + 0*C L 3 +
        0*C L 4 + 0*C L 5 + 0*C L 6 := test [0,0,0,0,0,1]
    omega
  · have hh : 6804000 ≤ 378000*C L 0 + 420000*C L 1 + 302400*C L 2 + 151200*C L 3 +
        0*C L 4 + 0*C L 5 + 0*C L 6 := test [0,0,0,0,1]
    omega
  · have := size6 L
    clear price prev
    omega

theorem six_mod {L : List (Box 6)} (h : Modular L) : 76 ≤ L.length := by
  apply Nat.le_of_not_lt
  intro e
  obtain ⟨a,b,c,_⟩ := fringe h (by omega)
  have := surcharge h a b
  omega

end Ternary.Oak
