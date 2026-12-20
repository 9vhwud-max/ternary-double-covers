import Ternary.Joint

/-!
# Rooted signed cuts

Fix one root word. Each coordinate contributes either evaluation at its
root letter or the sum on the two other letters minus the root value.
Both tests take value one on constants. Their tensor products test a
double cover with total value two, so each needs a positive summand.
-/
namespace Ternary.Root
open Lower Chart Joint

variable {d : Nat}

def agreement : {n : Nat} → Point n → Box n → Nat
  | 0, _, _ => 0
  | _+1, r, b => if b.1 = .one r.1 then agreement r.2 b.2 + 1 else agreement r.2 b.2

private def test (r : Fin 3) (on : Bool) (f : Fin 3 → Int) :=
  if on then f 0 + f 1 + f 2 - 2 * f r else f r

private def side (r : Fin 3) (s : Side) (on : Bool) :=
  test r on (fun a => (s.hit a : Int))

def value : {n : Nat} → Point n → Box n → Word Bool n → Int
  | 0, _, _, _ => 1
  | _+1, r, b, m => side r.1 b.1 m.1 * value r.2 b.2 m.2

private def contract : {n : Nat} → Point n → Word Bool n → (Point n → Int) → Int
  | 0, _, _, f => f ()
  | _+1, r, m, f => test r.1 m.1 (fun a => contract r.2 m.2 (fun y => f (a,y)))

private theorem distribute (r : Point d) (m : Word Bool d) (c : Int)
    (f g : Point d → Int) :
    contract r m (fun x => c * f x + g x) = c * contract r m f + contract r m g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [contract,ih,test]
    split <;> grind

private theorem constants (r : Point d) (m : Word Bool d) (c : Int) :
    contract r m (fun _ => c) = c := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [contract,ih,test]
    split <;> omega

private theorem box_value (r : Point d) (m : Word Bool d) (b : Box d) :
    contract r m (fun x => hit b x) = value r b m := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have scale (a : Fin 3) :
        contract r.2 m.2 (fun y => (b.1.hit a : Int) * hit b.2 y) =
          (b.1.hit a : Int) * value r.2 b.2 m.2 := by
      simpa only [Int.add_zero,constants,ih] using
        distribute r.2 m.2 (b.1.hit a) (fun y => hit b.2 y) (fun _ => 0)
    simp only [value,contract,hit,Int.natCast_mul,scale,side,test]
    split <;> grind

private def sumZ {α : Type} (L : List α) (f : α → Int) := (L.map f).sum

private theorem linear (r : Point d) (m : Word Bool d) (L : List (Box d)) :
    contract r m (fun x => tally L x) = sumZ L (fun b => value r b m) := by
  induction L with
  | nil => simp [tally,sumZ,constants]
  | cons b L ih =>
    have := distribute r m 1 (fun x => hit b x) (fun x => tally L x)
    simp only [Int.one_mul,box_value,ih] at this
    simpa [tally,sumZ] using this

theorem signed_cut {L : List (Box d)} (h : Double L) (r : Point d) (m : Word Bool d) :
    (L.map (fun b => value r b m)).sum = 2 := by
  unfold Double at h
  change sumZ L _ = _
  rw [← linear]
  simp only [h,constants]
  rfl

private def pos (x : Int) : Nat := if 0 < x then 1 else 0

private def tallyPos (r : Point d) (b : Box d) :=
  maskSum d (fun m => pos (value r b m))

private def tallyNeg (r : Point d) (b : Box d) :=
  maskSum d (fun m => pos (-value r b m))

private theorem entries (r : Fin 3) (s : Side) :
    if s = .one r then side r s false = 1 ∧ side r s true = -1
    else (side r s false = 1 ∧ side r s true = 0) ∨
      (side r s false = 0 ∧ side r s true = 1) ∨
      (side r s false = 0 ∧ side r s true = 2) := by
  cases s <;> rename_i t <;> revert t r <;> decide

private theorem count (r : Point d) (b : Box d) :
    tallyPos r b + tallyNeg r b = 2^agreement r b ∧
    tallyPos r b = 2^(agreement r b - 1) := by
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    have ⟨ht,hp⟩ := ih r.2 b.2
    have hb := entries r.1 b.1
    unfold tallyPos tallyNeg at *
    simp only [maskSum,value,agreement]
    split
    · next e =>
      rw [ite_eq_left e] at hb
      simp only [hb.1,hb.2,Int.one_mul,Int.neg_mul,Int.neg_neg,Nat.pow_succ,
        Nat.add_sub_cancel]
      omega
    · next e =>
      rw [ite_eq_right e] at hb
      have dbl (x : Int) : pos (2*x) = pos x := by unfold pos; split <;> split <;> omega
      have dn (x : Int) : pos (-(2*x)) = pos (-x) := by unfold pos; split <;> split <;> omega
      rcases hb with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩ <;>
        simp only [u,v,Int.one_mul,Int.zero_mul,Int.neg_zero,show pos 0 = 0 by decide,
          dbl,dn,mask_zero,Nat.zero_add,Nat.add_zero] <;> exact ⟨ht,hp⟩

private theorem any_pos {α : Type} (L : List α) (f : α → Int) (h : 0 < (L.map f).sum) :
    1 ≤ total L (fun a => pos (f a)) := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    rw [total_cons]
    simp only [List.map_cons,List.sum_cons] at h
    by_cases e : 0 < f a
    · simp [pos,e]
    · have := ih (by omega); omega

private def bonus : {n : Nat} → Word Bool n → Nat
  | 0, _ => 1
  | _+1, m => if m.1 then 0 else bonus m.2

private theorem extra (r : Point d) (m : Word Bool d) :
    bonus m = 0 ∨ (bonus m = 1 ∧ ∀ b : Box d, pos (value r b m) = hit b r) := by
  induction d with
  | zero => right; exact ⟨rfl,fun _ => rfl⟩
  | succ d ih =>
    simp only [bonus]
    split
    · exact .inl rfl
    · next e =>
      rcases ih r.2 m.2 with h|⟨h,ht⟩
      · exact .inl h
      right
      refine ⟨h,?_⟩
      intro b
      have hb : side r.1 b.1 m.1 = (b.1.hit r.1 : Int) := by simp [side,test,e]
      have hc : b.1.hit r.1 = 0 ∨ b.1.hit r.1 = 1 := by
        cases b.1 <;> simp [Side.hit] <;> grind
      rcases hc with hc|hc <;>
        simp [value,hb,hc,hit,ht,show pos 0 = 0 by decide]

private theorem bonus_sum (n : Nat) : maskSum n (fun m => 1+bonus m) = 2^n + 1 := by
  have ones (d : Nat) : maskSum d (fun _ => 1) = 2^d := by
    induction d with
    | zero => rfl
    | succ d ih => simp only [maskSum,ih,Nat.pow_succ]; omega
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [maskSum,bonus,ones,ih,Nat.pow_succ]
    omega

private theorem monotone {f g : Word Bool d → Nat} (h : ∀ m, f m ≤ g m) :
    maskSum d f ≤ maskSum d g := by
  induction d with
  | zero => exact h ()
  | succ d ih =>
    rw [maskSum,maskSum]
    exact Nat.add_le_add (ih (fun m => h (false,m))) (ih (fun m => h (true,m)))

/-- The strict threshold, with a penalty for two or more coinciding singleton sides. -/
theorem root_bound {L : List (Box d)} (h : Double L) (r : Point d) :
    2^d + 1 ≤ total L (fun b => 2^(agreement r b - 1)) := by
  have each (m : Word Bool d) :
      1 + bonus m ≤ total L (fun b => pos (value r b m)) := by
    rcases extra r m with he|⟨he,hx⟩
    · rw [he,Nat.add_zero]
      exact any_pos L (fun b => value r b m) (by rw [signed_cut h]; decide)
    · simp only [he,hx]
      exact Nat.le_of_eq (h r).symm
  have swap (A : List (Box d)) :
      maskSum d (fun m => total A (fun b => pos (value r b m))) =
        total A (fun b => 2^(agreement r b - 1)) := by
    induction A with
    | nil => simp
    | cons b A ih =>
      simp only [total_cons,mask_add,ih]
      exact congrArg (· + _) (count r b).2
  rw [← bonus_sum,← swap]
  exact monotone each

theorem root_strict {L : List (Box d)} (h : Double L) (r : Point d)
    (hs : ∀ b ∈ L, agreement r b ≤ 1) : 2^d < L.length := by
  have hw := total_le L (fun b => 2^(agreement r b - 1)) (fun _ => 1) (by
    intro b hb
    rw [Nat.sub_eq_zero_of_le (hs b hb),Nat.pow_zero]; exact Nat.le_refl _)
  rw [total_const,Nat.one_mul] at hw
  exact Nat.le_trans (root_bound h r) hw

end Ternary.Root
