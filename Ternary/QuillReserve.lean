import Ternary.BirchFaces

/-! Parity of unreciprocated arrows improves the column bound in every odd dimension. -/
namespace Ternary.Quill
open Lower Chart Joint Zinc Birch
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


variable {d : Nat} {L : List (Box d)} {s i j : Fin d} {f : Fin d → Fin d}

private theorem transpose {m : Nat} (a : Fin d → Fin m → Nat) :
    sumI (fun i => sumI (a i)) = sumI (fun j => sumI (fun i => a i j)) := by
  induction d with
  | zero => simp [sumI,sumI_zero]
  | succ d ih =>
    rw [sumI,ih (fun i => a i.succ)]
    conv => rhs; arg 1; ext j; rw [sumI]
    rw [sumI_add]

private theorem two_terms (a : Fin d → Nat) (ne : i ≠ j) :
    a i + a j ≤ sumI a := by
  have h := sumI_mono (fun k => show a i * (if k=i then 1 else 0) +
      a j * (if k=j then 1 else 0) ≤ a k by
    by_cases b : k=i
    · simp [b,ne]
    by_cases c : k=j
    · simp [c,Ne.symm ne]
    simp [b,c])
  simpa only [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] using h

def singles (s : Fin d) (f : Fin d → Fin d) :=
  sumI (fun i => sumI (spill s f i))

theorem parity (u : Charged L s f) :
    ∃ n, singles s f + 2*n = d-1 := by
  let A (i j : Fin d) := if i<j then min (pick s f i j) (pick s f j i) else 0
  have diag (i : Fin d) : pick s f i i = 0 := by
    by_cases h : i=s
    · simp [pick,h]
    simp [pick,h,(u.chosen i h).1]
  have eq (i) : (fun j => spill s f i j + A i j + A j i) = pick s f i := by
    funext j
    unfold spill A
    by_cases h : i=j
    · subst j; simp [diag]
    split <;> split <;> omega
  have e (i) : sumI (spill s f i) + sumI (A i) + sumI (fun j => A j i) = sumI (pick s f i) := by
    rw [← sumI_add,← sumI_add,eq]
  have g := congrArg sumI (funext e)
  rw [sumI_add,sumI_add,← transpose A,amount] at g
  refine ⟨sumI (fun i => sumI (A i)),?_⟩
  unfold singles; omega

/-- Count the reserve on the specified edge and all unreciprocated
choices elsewhere, without charging the edge twice. -/
theorem reserve (u : Charged L s f) (ne : i ≠ j) :
    loss L s f i j + singles s f + 2*(d-1) ≤
    C L 2 + spill s f i j + spill s f j i := by
  let a (i j : Fin d) := loss L s f i j - (spill s f i j + spill s f j i)
  have eq (i) : (fun j => a i j + spill s f i j + spill s f j i) = loss L s f i := by
    funext j; unfold a loss
    have := u.budget i j
    omega
  have e (i) : sumI (a i) + sumI (spill s f i) + sumI (fun j => spill s f j i) =
      sumI (loss L s f i) := by rw [← sumI_add,← sumI_add,eq]
  have g := congrArg sumI (funext e)
  rw [sumI_add,sumI_add,← transpose (spill s f)] at g
  have p := two_terms (fun i => sumI (a i)) ne
  have q := sumI_ge (a i) j
  have r := sumI_ge (a j) i
  have sym : a j i = a i j := by
    unfold a loss Birch.bill
    rw [Xij_symm L j i]
    omega
  rw [sym] at r
  have b := u.total
  change loss L s f i j - (spill s f i j + spill s f j i) ≤ _ at q r
  unfold singles
  omega

theorem odd_column (u : Charged L s f) (ne : i ≠ j) (odd : (d-1)%2 = 0) :
    Xi L j + Xij L i j + 2*(d-1) ≤ C L 2 + 4 := by
  have cap := u.cap ne
  have one (a b : Fin d) : pick s f a b ≤ 1 := by unfold pick; grind
  have := one i j
  have := one j i
  unfold Birch.bill at cap
  by_cases h : j = s
  · subst j
    have zz : pick s f s i = 0 := by simp [pick]
    have k := u.centre
    by_cases a : pick s f i s = 0
    · omega
    have p := reserve u ne
    have w : spill s f i s ≤ singles s f :=
      Nat.le_trans (sumI_ge _ s) (sumI_ge (fun r => sumI (spill s f r)) i)
    obtain ⟨t,e⟩ := parity u
    unfold loss spill Birch.bill at p
    unfold spill at w
    omega
  rw [u.off j h]; omega

end Ternary.Quill
