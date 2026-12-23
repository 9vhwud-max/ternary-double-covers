import Ternary.CedarBin

/-! Carry-free addition and a verified lane test on arbitrary-precision natural numbers. -/
namespace Ternary.Cedar
open Lower Chart Joint Zinc Birch Support Xylem Wren
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

/-- Sixteen little-endian base-256 digits. Only natural-number
operations are used, both here and in the finite computations. -/
def byte (x y : Nat) := x + 256*y

def pack (u : P4) : Nat :=
  (byte u.1.1.1.1 (byte u.1.1.1.2 (byte u.1.1.2.1 (byte u.1.1.2.2 (byte u.1.2.1.1 (byte u.1.2.1.2 (byte u.1.2.2.1 (byte u.1.2.2.2
    (byte u.2.1.1.1 (byte u.2.1.1.2 (byte u.2.1.2.1 (byte u.2.1.2.2 (byte u.2.2.1.1 (byte u.2.2.1.2 (byte u.2.2.2.1 (byte u.2.2.2.2 0))))))))))))))))

def guard : Nat := 170808403787765189503184116671632670848

def sub (x v : Nat) := (((v + guard - x) &&& guard) == guard)

private theorem add_byte {a b c d e : Nat} (h : e = c+d) :
    byte (a+b) e = byte a c + byte b d := by unfold byte; omega

theorem pack_plus (a b : P4) : pack (add4 a b) = pack a + pack b := by
  simp only [pack,add4,add,shape]
  iterate 16 apply add_byte
  rfl

private theorem high {x : Nat} (h : x < 128) : (128+x) &&& 128 = 128 := by
  have a := Nat.and_div_two_pow (a:=128+x) (b:=128) (n:=7)
  have b := Nat.and_mod_two_pow (a:=128+x) (b:=128) (n:=7)
  rw [show (128+x)/2^7 = 1 by omega] at a
  rw [show 128 % 2^7 = 0 by decide,Nat.and_zero] at b
  change ((128+x) &&& 128)/128 = 1 at a
  omega

private theorem block {x y g : Nat} (h : x < 128) (u : y &&& g = g) :
    (128+x+256*y) &&& (128+256*g) = 128+256*g := by
  have a := Nat.and_div_two_pow (a:=128+x+256*y) (b:=128+256*g) (n:=8)
  have b := Nat.and_mod_two_pow (a:=128+x+256*y) (b:=128+256*g) (n:=8)
  rw [show (128+x+256*y)/2^8=y by omega,show (128+256*g)/2^8=g by omega,u] at a
  rw [show (128+x+256*y)%2^8=128+x by omega,show (128+256*g)%2^8=128 by omega,high h] at b
  omega

private def guards : Nat → Nat
  | 0 => 0
  | k+1 => 128+256*guards k

private theorem step {n x y : Nat} (h : x < 128)
    (p : (y + guards n) &&& guards n = guards n) :
    (x + 256*y + guards (n+1)) &&& guards (n+1) = guards (n+1) := by
  rw [guards,show x+256*y+(128+256*guards n) = 128+x+256*(y+guards n) by omega]
  exact block h p

theorem guarded {u : P4} (t : mass4 u < 128) : (pack u + guard) &&& guard = guard := by
  rw [show guard=guards 16 by decide +kernel]
  simp only [mass4,c40,c41,c42,c43,c44] at t
  unfold pack
  iterate 16
    refine step (by omega) ?_
  rfl

theorem sub_ok {x v : P4} (h : fits4 x v = true) (t : mass4 v < 128) :
    sub (pack x) (pack v) = true := by
  let d := minus4 v x
  have e : v = add4 x d := by
    simp only [fits4,Xylem.fits,Bool.and_eq_true] at h
    simp only [d,minus4,minus,add4,add,shape]
    have g {x y : Nat} (u : decide (x ≤ y) = true) : x+(y-x)=y :=
      Nat.add_sub_of_le (of_decide_eq_true u)
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,
      ⟨⟨⟨⟨⟨⟨h8,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩ := h
    iterate 4 all_goals apply Prod.ext
    all_goals exact (g (by assumption)).symm
  have p : mass4 d < 128 := by rw [e,plus_size] at t; omega
  unfold sub
  rw [e,pack_plus,show pack x + pack d + guard - pack x = pack d + guard by omega,guarded p]
  simp

end Ternary.Cedar
