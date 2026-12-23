import Ternary.QuillScan

/-! Byte arithmetic for the componentwise lower envelope. No machine-word assumptions. -/
namespace Ternary.Quill
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


def ones : Nat → Nat
  | 0 => 0
  | n+1 => 1+256*ones n

theorem and_byte {x y : Nat} (a : x < 256) (b : y < 256) (u v : Nat) :
    (byte x u &&& byte y v) = byte (x &&& y) (u &&& v) := by
  have d := Nat.and_div_two_pow (a:=byte x u) (b:=byte y v) (n:=8)
  have r := Nat.and_mod_two_pow (a:=byte x u) (b:=byte y v) (n:=8)
  unfold byte at *
  rw [show (x+256*u)/2^8=u by omega,show (y+256*v)/2^8=v by omega] at d
  rw [show (x+256*u)%2^8=x by omega,show (y+256*v)%2^8=y by omega] at r
  omega

private theorem low7 (x : Nat) : x &&& 127 = x%128 :=
  Nat.and_two_pow_sub_one_eq_mod x 7

private theorem high7 {x : Nat} (a : x < 256) :
    x &&& 128 = if x < 128 then 0 else 128 := by
  have d := Nat.and_div_two_pow (a:=x) (b:=128) (n:=7)
  have r := Nat.and_mod_two_pow (a:=x) (b:=128) (n:=7)
  rw [show 128%2^7=0 by decide,Nat.and_zero] at r
  split
  · rw [show x/2^7=0 by omega,Nat.zero_and] at d; omega
  · rw [show x/2^7=1 by omega,show 128/2^7=1 by decide,Nat.and_self] at d; omega

private def ceilByte (n a : Nat) := (a+ones n)/2 &&& (127*ones n)

private theorem ceil_step {n x u v : Nat} (a : x < 128) (e : ceilByte n u = v) :
    ceilByte (n+1) (byte x u) = byte ((x+1)/2) v := by
  simp only [ceilByte,ones] at e ⊢
  let t := (x+1)/2+128*((u+ones n)%2)
  have h : t<256 := by unfold t; omega
  rw [show (byte x u + (1+256*ones n))/2 = byte t ((u+ones n)/2) by
        unfold t byte; omega,
      show 127*(1+256*ones n)=byte 127 (127*ones n) by unfold byte; omega,
      and_byte h (by decide),low7,show t%128=(x+1)/2 by unfold t; omega,e]

private def raise (n a b : Nat) :=
  let s := a+128*ones n-b
  let t := s &&& (128*ones n)
  b+(s &&& (t-t/128))

private theorem max_step {n x y u v w : Nat} (a : x<128) (b : y<128)
    (ih : v ≤ 128*ones n ∧ raise n u v = w) :
    byte y v ≤ 128*ones (n+1) ∧
    raise (n+1) (byte x u) (byte y v) = byte (max x y) w := by
  obtain ⟨p,e⟩ := ih
  constructor
  · rw [ones]; unfold byte; omega
  let s := u+128*ones n-v
  let z := x+128-y
  let t := s &&& (128*ones n)
  have dv : t%128 = 0 := by
    have d := Nat.and_mod_two_pow (a:=s) (b:=128*ones n) (n:=7)
    rw [show 128*ones n%2^7=0 by omega,Nat.and_zero] at d
    exact d
  have z0 : z<256 := by unfold z; omega
  have st : byte x u + 128*ones (n+1) - byte y v = byte z s := by
    rw [ones]; unfold s z byte; omega
  change v+(s &&& (t-t/128)) = w at e
  unfold raise
  dsimp only
  rw [st,show 128*ones (n+1)=byte 128 (128*ones n) by rw [ones]; unfold byte; omega,
    and_byte z0 (by decide),high7 z0]
  change byte y v + (byte z s &&& (byte _ t - byte _ t / 128)) = _
  split
  · rw [show byte 0 t - byte 0 t / 128 = byte 0 (t-t/128) by unfold byte; omega,
      and_byte z0 (by decide),Nat.and_zero,Nat.max_eq_right (by unfold z at *; omega : x≤y)]
    unfold byte; omega
  · rw [show byte 128 t - byte 128 t / 128 = byte 127 (t-t/128) by unfold byte; omega,
      and_byte z0 (by decide),low7,Nat.max_eq_left (by unfold z at *; omega : y≤x)]
    have h : z%128=x-y := by unfold z at *; omega
    rw [h]; unfold byte; unfold z at *; omega

def componentMax (a b : P4) : P4 :=
  ((((max a.1.1.1.1 b.1.1.1.1,max a.1.1.1.2 b.1.1.1.2),
  (max a.1.1.2.1 b.1.1.2.1,max a.1.1.2.2 b.1.1.2.2)),
  ((max a.1.2.1.1 b.1.2.1.1,max a.1.2.1.2 b.1.2.1.2),
  (max a.1.2.2.1 b.1.2.2.1,max a.1.2.2.2 b.1.2.2.2))),
  (((max a.2.1.1.1 b.2.1.1.1,max a.2.1.1.2 b.2.1.1.2),
  (max a.2.1.2.1 b.2.1.2.1,max a.2.1.2.2 b.2.1.2.2)),
  ((max a.2.2.1.1 b.2.2.1.1,max a.2.2.1.2 b.2.2.1.2),
  (max a.2.2.2.1 b.2.2.2.1,max a.2.2.2.2 b.2.2.2.2))))

def roundUp (a : P4) : P4 :=
  (((((a.1.1.1.1+1)/2,(a.1.1.1.2+1)/2),
  ((a.1.1.2.1+1)/2,(a.1.1.2.2+1)/2)),
  (((a.1.2.1.1+1)/2,(a.1.2.1.2+1)/2),
  ((a.1.2.2.1+1)/2,(a.1.2.2.2+1)/2))),
  ((((a.2.1.1.1+1)/2,(a.2.1.1.2+1)/2),
  ((a.2.1.2.1+1)/2,(a.2.1.2.2+1)/2)),
  (((a.2.2.1.1+1)/2,(a.2.2.1.2+1)/2),
  ((a.2.2.2.1+1)/2,(a.2.2.2.2+1)/2))))

theorem max_ok {a b : P4} (x : mass4 a < 128) (y : mass4 b < 128) :
    big (pack a) (pack b) = pack (componentMax a b) := by
  change raise 16 (pack a) (pack b) = _
  suffices pack b ≤ 128*ones 16 ∧
      raise 16 (pack a) (pack b) = pack (componentMax a b) from this.2
  simp only [pack,componentMax]
  simp only [mass4,c40,c41,c42,c43,c44,P0] at x y
  iterate 16
    refine max_step (by omega) (by omega) ?_
  exact ⟨by decide,rfl⟩

theorem half_ok {a : P4} (x : mass4 a < 128) :
    half (pack a) = pack (roundUp a) := by
  change ceilByte 16 (pack a) = _
  simp only [pack,roundUp]
  simp only [mass4,c40,c41,c42,c43,c44,P0] at x
  iterate 16
    refine ceil_step (by omega) ?_
  rfl

theorem pack_inverse {a : P4} (x : mass4 a < 128) : restore (pack a) = a := by
  simp only [mass4,c40,c41,c42,c43,c44,P0] at x
  iterate 4 all_goals apply Prod.ext
  all_goals simp only [restore,pack,byte,P0] <;> omega

end Ternary.Quill
