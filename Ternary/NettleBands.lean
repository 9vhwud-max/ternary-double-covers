import Ternary.NettleLoop

/-! Only a length of 22 can miss the price above the minimum. In particular
none of the remaining cases can be an exact cover. -/
namespace Ternary.Nettle
open Lower Chart Joint Support Xylem Wren Mallow
open Active (Modular)
set_option maxHeartbeats 4700000
set_option maxRecDepth 4096

def pay4 (a b c t z : Nat) : Nat := 613*a+566*b+472*c+414*t+368*z

def due (X : P4) : Nat := pay4 (c40 X) (c41 X) (c42 X) (c43 X) (c44 X)

def limits (a b c t z : Nat) : Prop :=
    162 ≤ a+2*b+4*c+8*t+16*z ∧ (a+2*b)%4=2 ∧
    6 ≤ 3*a+2*b ∧ 12 ≤ 2*a+2*b+c ∧ 54 ≤ 3*a+4*b+4*c+3*t

theorem layers {L : List (Box 4)} (h : Modular L) :
    limits (c40 (table L)) (c41 (table L)) (c42 (table L)) (c43 (table L)) (c44 (table L)) := by
  have test (f : List Nat) : allWeight 4 (fun t => 50400*coeff f t) 0 ≤
      total L (fun b => Active.Modular.budget 4 (coeff f) (pairs b)) :=
    Active.Modular.layer (coeff f) h
  simp only [rank_table L (Active.Modular.budget 4 _)] at test
  have u : 50400 ≤ c40 (table L)*25200+c41 (table L)*16800+c42 (table L)*0+
      c43 (table L)*0+c44 (table L)*0 := test [0,0,0,0,1]
  have v : 604800 ≤ c40 (table L)*100800+c41 (table L)*100800+c42 (table L)*50400+
      c43 (table L)*0+c44 (table L)*0 := test [0,0,0,1]
  have w : 2721600 ≤ c40 (table L)*151200+c41 (table L)*201600+c42 (table L)*201600+
      c43 (table L)*151200+c44 (table L)*0 := test [0,0,1]
  have vol := Active.Modular.volume h
  have rem := residue h
  rw [rank_table L (fun k => 2^k)] at vol rem
  simp only [limits,Nat.reducePow,Nat.reduceMul,Nat.pow_zero,Nat.mul_one,P0] at *
  omega

theorem large {a b c t z : Nat} (h : limits a b c t z)
    (m : 23 ≤ a+b+c+t+z) : 9786 ≤ pay4 a b c t z := by
  obtain ⟨_,_,i,j,k⟩ := h
  unfold pay4
  omega

def bands : List (Nat × Nat × Nat × Nat × Nat) := [
  (0,3,6,6,7), (0,3,6,7,6), (0,3,6,8,5), (0,3,6,9,4),
  (0,3,7,5,7), (0,3,7,6,6), (0,3,7,7,5), (0,3,8,4,7),
  (0,3,8,5,6), (0,3,9,2,8), (0,3,9,3,7), (0,3,10,1,8),
  (0,5,2,9,6), (0,5,2,10,5), (0,5,3,8,6), (0,5,4,6,7),
  (2,0,8,6,6), (2,0,8,7,5), (2,0,9,4,7), (2,0,9,5,6),
  (2,0,10,3,7), (2,2,4,8,6)]

private def smallBands : Bool :=
  upto (fun a => upto (fun b => upto (fun c => upto (fun t =>
    let z := 22-a-b-c-t
    if 162 ≤ a+2*b+4*c+8*t+16*z ∧ (a+2*b)%4 = 2 ∧
        6 ≤ 3*a+2*b ∧ 12 ≤ 2*a+2*b+c ∧ 54 ≤ 3*a+4*b+4*c+3*t ∧
        pay4 a b c t z < 9786 then
      decide (162 < a+2*b+4*c+8*t+16*z ∧ (a,b,c,t,z) ∈ bands) else true)
    (22-a-b-c)) (22-a-b)) 8) 6

theorem narrow22 {a b c t z : Nat} (m : a+b+c+t+z=22)
    (h : limits a b c t z) (loss : pay4 a b c t z < 9786) :
    162 < a+2*b+4*c+8*t+16*z ∧ (a,b,c,t,z) ∈ bands := by
  obtain ⟨s,l,u,v,w⟩ := h
  have q : smallBands = true := by decide +kernel
  unfold smallBands at q
  have low := loss
  unfold pay4 at low
  have a1 := upto_use (v:=a) q (by omega)
  have a2 := upto_use (v:=b) a1 (by omega)
  have a3 := upto_use (v:=c) a2 (by omega)
  have a4 := upto_use (v:=t) a3 (by omega)
  simpa only [show 22-a-b-c-t=z by omega,s,l,u,v,w,loss,and_self,ite_true,
    decide_eq_true_eq] using a4

end Ternary.Nettle
