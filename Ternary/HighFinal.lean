import Ternary.HighLocal
/-! Keep the full outside reserves when pooling the new local bounds. -/
namespace Ternary.Active.Refine.Foot.Offset.High
open Chart Lower Corner Cascade Toll Toll.Contact RG SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}


theorem closed (h : Double L) (w : Five L) (bin : ∀ x, K x ≤ 1) (const : ClosedOn L K) :
    696*census 1 1 K + 294*subtotal K (single L) ≤
      765*subtotal K (count L) + 240*subtotal K (lateHole L) := by
  let R := K
  let f (x : Window d) := 696 + 294*single L x
  let g (x : Window d) := 765*count L x + 240*lateHole L x
  suffices subtotal R f ≤ subtotal R g by
    simp only [subtotal,f,g,R,Nat.mul_add,Nat.mul_left_comm _ 294,Nat.mul_left_comm _ 765,
      Nat.mul_left_comm _ 240,Nat.mul_comm _ 696,census_add,census_mul] at this
    exact this
  apply Nat.le_of_not_lt; intro bad
  unfold subtotal at bad
  obtain ⟨K,b,cl,loss,path⟩ := minimal _ _ bad L
  obtain ⟨x,t,k⟩ : ∃ x, K x ≠ 0 ∧ R x ≠ 0 := by
    apply Classical.byContradiction; intro n
    apply Nat.not_le_of_lt loss
    apply census_mono; intro x
    by_cases q : K x=0
    · simp [q]
    simp [show R x=0 from Classical.byContradiction fun p => n ⟨x,q,p⟩]
  have same (y) (u : Walk L x y) : R y = R x := by
    induction u with
    | here => rfl
    | step _ e v ih => exact (const _ _ e v).trans ih
  have eq (y) : K y * R y = K y := by
    by_cases n : K y=0
    · simp [n]
    have p : R x=1 := by have z : R x≤1 := bin x; omega
    rw [same _ (path x y t n),p,Nat.mul_one]
  simp only [←Nat.mul_assoc (K _) (R _),eq] at loss
  obtain ⟨a,ha,z⟩ : ∃ a, K a ≠ 0 ∧ count L a = 0 := by
    apply Classical.byContradiction; intro no
    apply Nat.not_le_of_lt loss
    apply census_mono; intro x
    by_cases n : K x = 0
    · simp [n]
    apply Nat.mul_le_mul_left
    have m : count L x ≠ 0 := fun e => no ⟨x,n,e⟩
    have u : count L x % 4 + 2*carry L x = 2 := carry_formula h x
    have s : single L x ≤ 1 := by unfold single; split <;> omega
    unfold f g
    omega
  obtain ⟨i,hi⟩ := live_at h z
  have fix (x) (m : K x ≠ 0) := (fixed_outside hi (path a x ha m)).1
  have s : Island L K a i := ⟨b,cl,by have := b a; omega,z,hi,fun x => path a x ha,fix,
    size_bound _ _ _ b fix⟩
  have e := island h w s
  simp only [f,g,Nat.mul_add,Nat.mul_left_comm _ 294,Nat.mul_left_comm _ 765,
    Nat.mul_left_comm _ 240,Nat.mul_comm _ 696,census_add,census_mul] at loss
  exact Nat.not_le_of_lt loss e



theorem conserved (h : Double L) (w : Five L) :
    232*4^d + 15*census 1 1 (rest L) + 2*surplus L + 2*subtotal (rest L) (thinMass L) <
      255*(2^d*L.length) := by
  have bound (x) : 2*single L x ≤ count L x := by
    have p : count L x%4+2*carry L x=2 := carry_formula h x
    unfold single; split <;> omega
  have up := census_mono 1 1 (fun x => Nat.mul_le_mul_left (rest L x) (bound x))
  simp only [Nat.mul_left_comm _ 2,census_mul] at up
  change 2*subtotal (rest L) (single L) ≤ subtotal (rest L) (count L) at up
  have ext : 120*subtotal (rest L) (count L) = 120*census 1 1 (rest L) +
      40*subtotal (rest L) (single L) + subtotal (rest L) (thinMass L) + surplus L := by
    have := needy_rest h
    unfold surplus due rest at *
    omega
  have n := closed h w (needy_bin L) (needy_closed L)
  have l : census 1 1 (late L) = census 1 1 (lateHole L) +
      census 1 1 (fun x => occupied L x * late L x) := by
    rw [←census_add]
    apply congrArg (census 1 1)
    funext x; unfold lateHole emptyAt occupied; split <;> simp
  have c := census_mono 1 1 (late_single L)
  have b := late_occupied h w
  have p := compulsory h
  have g := partition (needy_bin L) (count L)
  rw [census_count] at g
  have a := partition (needy_bin L) (fun _ => 1)
  simp only [subtotal,Nat.mul_one,census_const] at a
  rw [Nat.one_mul] at a
  change census 1 1 (needy L) + census 1 1 (rest L) = 4^d at a
  have f := partition (needy_bin L) (single L)
  have o := partition (needy_bin L) (lateHole L)
  unfold rest at *
  omega


theorem uniform (h : Double L) (w : Five L) : 232*2^d < 255*L.length := by
  have := conserved h w
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [Nat.mul_left_comm,←Nat.mul_pow,show 2*2=4 by decide,Nat.mul_left_comm]
  omega

theorem enough (h : Double L) (w : Five L)
    (credit : 23*4^d ≤ 15*census 1 1 (rest L) + 2*surplus L + 2*subtotal (rest L) (thinMass L)) :
    2^d < L.length := by
  have := conserved h w
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [←Nat.mul_pow,show 2*2=4 by decide]
  omega

end Ternary.Active.Refine.Foot.Offset.High
