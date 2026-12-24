import Ternary.PipitNative

/-! An optimal linear price allowing for the number of affine leaves. -/
namespace Ternary.Pipit
open Lower Chart FiberPair Junco Tilia Oriole
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K E H : Ax} {L A B : Fam} {M N : Cargo} {i : Nat} {x y t : W} {b : Crate}

def Limit (I : Ax) (L : Fam) (q : Nat) :=
  128*full I L + 150*2^I.length ≤ (75*L.length + 51*q)*2^I.length

theorem rate_normal (s : Normal I L) (h : Valid I L) (d : I.Nodup) : Limit I L 0 := by
  have e := s.lines h d
  have n := s.1
  unfold Limit
  rw [s.2.1]
  by_cases v : 7 ≤ I.length
  · have := Nat.mul_le_mul_right (2^I.length) v
    rw [Nat.mul_zero,Nat.add_zero,Nat.mul_assoc 75,Nat.mul_assoc 2]
    omega
  rcases (show I.length = 3 ∨ I.length = 4 ∨ I.length = 5 ∨ I.length = 6 by omega)
    with a|a|a|a <;> rw [a] at e ⊢ <;> omega

theorem Limit.join (e : Split I L J K A B x y) (d : I.Nodup)
    (h : Valid I L) {q r : Nat} (l : Limit J (y::A) q) (u : Limit K (x::B) r) :
    Limit I L (q+r) := by
  have w := e.axes.length_eq;rw [List.length_append] at w
  have z := e.words.length_eq;rw [List.length_append] at z
  unfold Limit at *
  simp only [List.length_cons] at l u
  have a := Nat.mul_le_mul_right (2^K.length) l
  have b := Nat.mul_le_mul_right (2^J.length) u
  rw [e.full d h,w,z,Nat.pow_add];grind

theorem Limit.idle {c : Z} (v : Constant L i c) (hi : i ∈ I) (d : I.Nodup)
    (h : Valid I L) {q : Nat} (l : Limit (I.erase i) L q) : Limit I L q := by
  have len : I.length = (I.erase i).length + 1 := by
    rw [List.length_erase_of_mem hi];have := List.length_pos_of_mem hi;omega
  unfold Limit at *
  rw [v.lines h d hi,len,Nat.pow_succ];grind

theorem rate_affine (s : Nine I L) (h : Valid I L) (d : I.Nodup) : Limit I L 1 := by
  have u := class4 h d s.1;have m := s.2.1
  have f : full I L = 72 := by unfold Good4 at u;omega
  unfold Limit;rw [s.1,m,f];decide

theorem rate_small (l : I.length < 2) (h : Valid I L) (d : I.Nodup) (p : 0 < L.length) :
    Limit I L 0 := by
  unfold Limit
  rcases (show I.length=0 ∨ I.length=1 by omega) with n|n
  · have g := class0 h d n;unfold Good0 at g;rw [n];omega
  · have g := class1 h d n;unfold Good1 at g;rw [n];omega

end Ternary.Pipit
