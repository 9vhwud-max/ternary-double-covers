import Ternary.QuillDigits

/-! Reading projected totals directly from packed words. -/
namespace Ternary.Quill
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


private theorem stay {x a b n : Nat} (h : x < 256)
    (s : (a &&& b)%255 = n%255) :
    (byte x a &&& byte 255 b)%255=(x+n)%255 := by
  have c : x &&& 255 = x%256 := Nat.and_two_pow_sub_one_eq_mod x 8
  rw [and_byte h (by decide),c,Nat.mod_eq_of_lt h]
  unfold byte; omega

private theorem skipByte {x a b n : Nat} (h : x < 256)
    (s : (a &&& b)%255 = n%255) :
    (byte x a &&& byte 0 b)%255=n%255 := by
  rw [and_byte h (by decide),Nat.and_zero]
  unfold byte; omega

theorem mass_code {a : P4} (x : mass4 a < 128) : pack a%255 = mass4 a := by
  simp only [pack,byte,mass4,c40,c41,c42,c43,c44,P0] at *
  omega

def omit0 (a : P4) : Nat :=
  a.1.1.1.1+a.1.1.2.1+a.1.2.1.1+a.1.2.2.1+a.2.1.1.1+a.2.1.2.1+a.2.2.1.1+a.2.2.2.1

theorem omit0_code {a : P4} (x : mass4 a < 128) :
    m0 (pack a) = omit0 a := by
  simp only [mass4,c40,c41,c42,c43,c44,P0] at x
  change (pack a &&& (byte 255 (byte 0 (byte 255 (byte 0 (byte 255 (byte 0 (byte 255 (byte 0 (byte 255 (byte 0 (byte 255 (byte 0 (byte 255 (byte 0 (byte 255 (byte 0 0)))))))))))))))))%255 = _
  refine Eq.trans (b:=(a.1.1.1.1+(a.1.1.2.1+(a.1.2.1.1+(a.1.2.2.1+(a.2.1.1.1+(a.2.1.2.1+(a.2.2.1.1+(a.2.2.2.1+0))))))))%255) ?_ ?_
  · unfold pack
    refine stay (by omega) ?_
    refine skipByte (by omega) ?_
    refine stay (by omega) ?_
    refine skipByte (by omega) ?_
    refine stay (by omega) ?_
    refine skipByte (by omega) ?_
    refine stay (by omega) ?_
    refine skipByte (by omega) ?_
    refine stay (by omega) ?_
    refine skipByte (by omega) ?_
    refine stay (by omega) ?_
    refine skipByte (by omega) ?_
    refine stay (by omega) ?_
    refine skipByte (by omega) ?_
    refine stay (by omega) ?_
    refine skipByte (by omega) ?_
    rfl
  · simp only [omit0,P0]; rw [Nat.mod_eq_of_lt (by omega)]; omega

def omit1 (a : P4) : Nat :=
  a.1.1.1.1+a.1.1.1.2+a.1.2.1.1+a.1.2.1.2+a.2.1.1.1+a.2.1.1.2+a.2.2.1.1+a.2.2.1.2

theorem omit1_code {a : P4} (x : mass4 a < 128) :
    m1 (pack a) = omit1 a := by
  simp only [mass4,c40,c41,c42,c43,c44,P0] at x
  change (pack a &&& (byte 255 (byte 255 (byte 0 (byte 0 (byte 255 (byte 255 (byte 0 (byte 0 (byte 255 (byte 255 (byte 0 (byte 0 (byte 255 (byte 255 (byte 0 (byte 0 0)))))))))))))))))%255 = _
  refine Eq.trans (b:=(a.1.1.1.1+(a.1.1.1.2+(a.1.2.1.1+(a.1.2.1.2+(a.2.1.1.1+(a.2.1.1.2+(a.2.2.1.1+(a.2.2.1.2+0))))))))%255) ?_ ?_
  · unfold pack
    refine stay (by omega) ?_
    refine stay (by omega) ?_
    refine skipByte (by omega) ?_
    refine skipByte (by omega) ?_
    refine stay (by omega) ?_
    refine stay (by omega) ?_
    refine skipByte (by omega) ?_
    refine skipByte (by omega) ?_
    refine stay (by omega) ?_
    refine stay (by omega) ?_
    refine skipByte (by omega) ?_
    refine skipByte (by omega) ?_
    refine stay (by omega) ?_
    refine stay (by omega) ?_
    refine skipByte (by omega) ?_
    refine skipByte (by omega) ?_
    rfl
  · simp only [omit1,P0]; rw [Nat.mod_eq_of_lt (by omega)]; omega

def omit2 (a : P4) : Nat :=
  a.1.1.1.1+a.1.1.1.2+a.1.1.2.1+a.1.1.2.2+a.2.1.1.1+a.2.1.1.2+a.2.1.2.1+a.2.1.2.2

theorem omit2_code {a : P4} (x : mass4 a < 128) :
    m2 (pack a) = omit2 a := by
  simp only [mass4,c40,c41,c42,c43,c44,P0] at x
  change (pack a &&& (byte 255 (byte 255 (byte 255 (byte 255 (byte 0 (byte 0 (byte 0 (byte 0 (byte 255 (byte 255 (byte 255 (byte 255 (byte 0 (byte 0 (byte 0 (byte 0 0)))))))))))))))))%255 = _
  refine Eq.trans (b:=(a.1.1.1.1+(a.1.1.1.2+(a.1.1.2.1+(a.1.1.2.2+(a.2.1.1.1+(a.2.1.1.2+(a.2.1.2.1+(a.2.1.2.2+0))))))))%255) ?_ ?_
  · unfold pack
    refine stay (by omega) ?_
    refine stay (by omega) ?_
    refine stay (by omega) ?_
    refine stay (by omega) ?_
    refine skipByte (by omega) ?_
    refine skipByte (by omega) ?_
    refine skipByte (by omega) ?_
    refine skipByte (by omega) ?_
    refine stay (by omega) ?_
    refine stay (by omega) ?_
    refine stay (by omega) ?_
    refine stay (by omega) ?_
    refine skipByte (by omega) ?_
    refine skipByte (by omega) ?_
    refine skipByte (by omega) ?_
    refine skipByte (by omega) ?_
    rfl
  · simp only [omit2,P0]; rw [Nat.mod_eq_of_lt (by omega)]; omega

def omit3 (a : P4) : Nat :=
  a.1.1.1.1+a.1.1.1.2+a.1.1.2.1+a.1.1.2.2+a.1.2.1.1+a.1.2.1.2+a.1.2.2.1+a.1.2.2.2

theorem omit3_code {a : P4} (x : mass4 a < 128) :
    m3 (pack a) = omit3 a := by
  simp only [mass4,c40,c41,c42,c43,c44,P0] at x
  change (pack a &&& (byte 255 (byte 255 (byte 255 (byte 255 (byte 255 (byte 255 (byte 255 (byte 255 (byte 0 (byte 0 (byte 0 (byte 0 (byte 0 (byte 0 (byte 0 (byte 0 0)))))))))))))))))%255 = _
  refine Eq.trans (b:=(a.1.1.1.1+(a.1.1.1.2+(a.1.1.2.1+(a.1.1.2.2+(a.1.2.1.1+(a.1.2.1.2+(a.1.2.2.1+(a.1.2.2.2+0))))))))%255) ?_ ?_
  · unfold pack
    refine stay (by omega) ?_
    refine stay (by omega) ?_
    refine stay (by omega) ?_
    refine stay (by omega) ?_
    refine stay (by omega) ?_
    refine stay (by omega) ?_
    refine stay (by omega) ?_
    refine stay (by omega) ?_
    refine skipByte (by omega) ?_
    refine skipByte (by omega) ?_
    refine skipByte (by omega) ?_
    refine skipByte (by omega) ?_
    refine skipByte (by omega) ?_
    refine skipByte (by omega) ?_
    refine skipByte (by omega) ?_
    refine skipByte (by omega) ?_
    rfl
  · simp only [omit3,P0]; rw [Nat.mod_eq_of_lt (by omega)]; omega

def height (u : P4) : Nat := c41 u + 2*c42 u + 3*c43 u + 4*c44 u

theorem height_balance (u : P4) :
    height u + omit0 u + omit1 u + omit2 u + omit3 u = 4*mass4 u := by
  simp only [height,omit0,omit1,omit2,omit3,mass4,c40,c41,c42,c43,c44,P0]
  omega

theorem height_add (u v : P4) : height (add4 u v) = height u + height v := by
  simp only [height,add4,add,shape,P0,c41,c42,c43,c44]
  omega

structure Thin (v : P4) : Prop where
  size : mass4 v ≤ 41
  d0 : omit0 v ≤ 16
  d1 : omit1 v ≤ 16
  d2 : omit2 v ≤ 16
  d3 : omit3 v ≤ 16
  rate : height v ≤ 103

def remRoom (h : Nat) := 103 + m0 h + m1 h + m2 h + m3 h - 4*(h%255)

theorem Thin.word {v : P4} (p : Thin v) :
    light (pack v) = true ∧ remRoom (pack v) + height v = 103 := by
  obtain ⟨a,b,c,d,e,f⟩ := p
  have g : mass4 v < 128 := by omega
  have := height_balance v
  simp only [light,remRoom,mass_code g,omit0_code g,omit1_code g,omit2_code g,omit3_code g,
    Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,?_⟩,?_⟩ <;> omega

theorem Thin.down {u v : P4} (p : Thin (add4 u v)) : Thin u := by
  obtain ⟨a,b,c,d,e,f⟩ := p
  rw [plus_size] at a
  rw [height_add] at f
  simp only [omit0,omit1,omit2,omit3,add4,add,shape,P0] at b c d e
  constructor <;> (try simp only [omit0,omit1,omit2,omit3,P0]) <;> omega

end Ternary.Quill
