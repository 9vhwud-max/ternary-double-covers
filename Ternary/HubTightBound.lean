import Ternary.HubTightRate
namespace Ternary.Active.Refine.Foot.Offset.HubTight
open Chart Lower Corner Cascade Toll Toll.Contact RG Front
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}


/-- Transfer a local bound through the second-rank estimate, without assuming
that its transfers respect island boundaries. -/
theorem sum_rate (h : Double L) (w : Five L) {A C : Nat} (R D : Nat) (eq : 5*R = 6*D) (side : A + R ≤ 2*C)
    (each : ∀ K a i, Island L K a i → A*census 1 1 K + R*subtotal K (single L) ≤
      C*subtotal K (count L) + D*subtotal K (lateHole L)) :
    A*2^d ≤ C*L.length := by
  let f (x) := C*count L x + D*lateHole L x
  let g (x) := A + R*single L x
  suffices census 1 1 g ≤ census 1 1 f by
    have z := Nat.mul_le_mul_left D (Front.second h w)
    rw [Nat.mul_left_comm D 5,Nat.mul_left_comm D 6,←Nat.mul_assoc 6,←eq,Nat.mul_assoc] at z
    simp only [f,g,census_add,census_mul,census_const,census_count,show 1+3*1=4 by rfl]
      at *
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
    rw [Nat.mul_left_comm,←Nat.mul_pow,show 2*2=4 by rfl,Nat.mul_left_comm]; omega
  apply Nat.le_of_not_lt; intro bad
  obtain ⟨K,b,cl,loss,path⟩ := minimal _ _ bad L
  obtain ⟨a,ha,z⟩ : ∃ a, K a ≠ 0 ∧ count L a = 0 := by
    apply Classical.byContradiction; intro no
    apply Nat.not_le_of_lt loss
    apply census_mono; intro x
    by_cases n : K x = 0
    · simp [n]
    apply Nat.mul_le_mul_left
    have m : count L x ≠ 0 := fun e => no ⟨x,n,e⟩
    have u : count L x % 4 + 2*carry L x = 2 := carry_formula h x
    have p : single L x ≤ 1 := by unfold single; split <;> omega
    have := Nat.mul_le_mul_left C (show 2 ≤ count L x by omega)
    have := Nat.mul_le_mul_left R p
    unfold f g; omega
  obtain ⟨i,hi⟩ := live_at h z
  have fix (x) (m : K x ≠ 0) := (fixed_outside hi (path a x ha m)).1
  have s : Island L K a i := ⟨b,cl,by have := b a; omega,z,hi,fun x => path a x ha,fix,
    size_bound _ _ _ b fix⟩
  have e := each _ _ _ s
  simp only [f,g,Nat.mul_add,Nat.mul_left_comm (K _) C,Nat.mul_left_comm (K _) D,
    Nat.mul_left_comm (K _) R,Nat.mul_comm (K _) A,census_add,census_mul] at loss
  exact Nat.not_le_of_lt loss e

private theorem odd_factor (d m : Nat) : 111*2^d ≠ 122*m := by
  suffices ∀ n, 111*2^d ≠ 61*n from fun e => this (2*m) (by omega)
  clear m
  induction d with
  | zero => intro n; omega
  | succ d ih =>
    intro n; rw [Nat.pow_succ]
    intro e; exact ih (n/2) (by omega)

theorem uniform (h : Double L) (w : Five L) : 111 * 2^d < 122 * L.length :=
  Nat.lt_of_le_of_ne (sum_rate h w 48 40 (by decide) (by decide) (fun _ _ _ s => island h w s)) (odd_factor _ _)

end Ternary.Active.Refine.Foot.Offset.HubTight
