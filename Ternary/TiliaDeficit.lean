import Ternary.TiliaRealize

/-! A sharp four-periodic bound for the price at fixed dimension. -/
namespace Ternary.Tilia
open Lower Chart FiberPair Junco
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {j k d m n t u x y : Nat}

theorem linear (d : Nat) : 2*d ≤ 2^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos d
    omega

theorem scale (j k : Nat) (p : 0 < j) : j + k ≤ j * 2^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ,←Nat.mul_assoc];omega

def Gap (d x : Nat) := (d%4 = 0 ∨ 2^d ≤ x) ∧ (d%4 ≤ 1 ∨ 2^d+2*d ≤ x)

theorem Gap.spread (l : 0 < j) (z : 2^j+2*j ≤ x) :
    2^(j+k)+2*(j+k) ≤ 2^k*x := by
  have a := Nat.mul_le_mul_left (2^k) z
  have b := scale j k l
  rw [Nat.pow_add];grind

theorem Gap.join (l : 0 < j) (r : 0 < k) (a : Gap j x) (b : Gap k y) :
    Gap (j+k) (2^k*x+2^j*y) := by
  unfold Gap at a b ⊢
  by_cases h : 2^j+2*j ≤ x
  · have := Gap.spread (k:=k) l h;omega
  by_cases e : 2^k+2*k ≤ y
  · have t := Gap.spread (k:=j) r e;rw [Nat.add_comm k] at t;omega
  have u : j%4 = 0 ∨ 2^(j+k) ≤ 2^k*x := by
    rcases a.1 with w|w
    · exact .inl w
    · right;rw [Nat.add_comm,Nat.pow_add];exact Nat.mul_le_mul_left _ w
  have v : k%4 = 0 ∨ 2^(j+k) ≤ 2^j*y := by
    rcases b.1 with w|w
    · exact .inl w
    · right;rw [Nat.pow_add];exact Nat.mul_le_mul_left _ w
  have := linear (j+k)
  omega

theorem Atlas.deficit (q : Atlas d m t) :
    ∃ x, m*2^d + 2*t + 2*x = 2*(2*d+1)*2^d ∧ Gap d x := by
  induction q with
  | point => exact ⟨0,by decide,by unfold Gap;decide⟩
  | affine => exact ⟨0,by decide,by unfold Gap;decide⟩
  | triangle => exact ⟨2,by decide,by unfold Gap;decide⟩
  | @normal d t h z =>
    exact ⟨2^d + 2*d,by grind,by unfold Gap;omega⟩
  | @idle d m t a ih =>
    obtain ⟨x,p,_⟩ := ih
    refine ⟨2*x+2*2^(d+1),?_,?_⟩
    · rw [Nat.pow_succ];grind
    · have := linear (d+1);unfold Gap;omega
  | @join j k m n t u l r a b ih ig =>
    obtain ⟨x,p,h⟩ := ih
    obtain ⟨y,w,e⟩ := ig
    refine ⟨_,?_,Gap.join l r h e⟩
    have z := congrArg (fun c => c*2^j*2^k)
      (show m+n-2+2=m+n by have := a.min;omega)
    have s := congrArg (fun c => c*2^k) p
    have g := congrArg (fun c => c*2^j) w
    rw [Nat.pow_add]
    grind

end Ternary.Tilia
