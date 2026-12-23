import Ternary.AsterExact

/-! The rank-two matching estimate with a quantitative defect term. -/
namespace Ternary.Birch
open Lower Chart Joint Zinc
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {s i j : Fin d} {f : Fin d → Fin d}

def pick (s : Fin d) (f : Fin d → Fin d) (i j : Fin d) :=
  if i = s then 0 else if j = f i then 1 else 0

def bill (s : Fin d) (f : Fin d → Fin d) (i j : Fin d) :=
  2 * (pick s f i j + pick s f j i)

def loss (L : List (Box d)) (s : Fin d) (f : Fin d → Fin d) (i j : Fin d) :=
  Xij L i j - bill s f i j

def spill (s : Fin d) (f : Fin d → Fin d) (i j : Fin d) :=
  pick s f i j - pick s f j i

def bad (L : List (Box d)) (s : Fin d) (f : Fin d → Fin d) (i : Fin d) :=
  if sumI (loss L s f i) = 0 then 0 else 1

structure Charged (L : List (Box d)) (s : Fin d) (f : Fin d → Fin d) : Prop where
  centre : Xi L s = 3
  off : ∀ i, i ≠ s → Xi L i = 0
  root : f s = s
  chosen : ∀ i, i ≠ s → i ≠ f i ∧ 3 ≤ Xij L i (f i)
  budget : ∀ i j, bill s f i j + spill s f i j + spill s f j i ≤ Xij L i j

private theorem transpose {m : Nat} (a : Fin d → Fin m → Nat) :
    sumI (fun i => sumI (a i)) = sumI (fun j => sumI (fun i => a i j)) := by
  induction d with
  | zero => simp [sumI,sumI_zero]
  | succ d ih =>
    rw [sumI,ih (fun i => a i.succ)]
    conv => rhs; arg 1; ext j; rw [sumI]
    rw [sumI_add]

theorem amount (s : Fin d) (f : Fin d → Fin d) :
    sumI (fun i => sumI (pick s f i)) = d-1 := by
  have hc (n : Nat) : sumI (fun _ : Fin n => 1) = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [sumI,ih]; omega
  have e : (fun i => sumI (pick s f i) + (if i=s then 1 else 0)) = fun _ => 1 := by
    funext i; by_cases h : i=s
    · unfold pick; simp [h,sumI_zero]
    · unfold pick; simp [h,sumI_delta]
  have := congrArg sumI e
  rw [sumI_add,sumI_delta,hc] at this
  omega

theorem charge (h : Double L) (ha : C L 0 = 0) (hb : C L 1 = 3) :
    ∃ (s : Fin d) (f : Fin d → Fin d), Charged L s f := by
  obtain ⟨s,hs,ho⟩ := star h ha hb
  have seek (i : Fin d) :
      ∃ j, (i=s → j=s) ∧ (i≠s → i≠j ∧ 3 ≤ Xij L i j ∧ (j≠s → arrow L i j)) := by
    by_cases hi : i = s
    · exact ⟨s,fun _ => rfl,fun hn => (hn hi).elim⟩
    · obtain ⟨j,hj⟩ := target h ha hs ho i hi
      exact ⟨j,fun e => (hi e).elim,fun _ => hj⟩
  let g (i : Fin d) := Classical.choose (seek i)
  have spec (i : Fin d) := Classical.choose_spec (seek i)
  change ∀ i, (i=s → g i=s) ∧
    (i≠s → i≠g i ∧ 3 ≤ Xij L i (g i) ∧ (g i≠s → arrow L i (g i))) at spec
  have task (i j : Fin d) (hp : pick s g i j ≠ 0) :
      i ≠ s ∧ j = g i ∧ i ≠ j ∧ 3 ≤ Xij L i j ∧ (j ≠ s → arrow L i j) := by
    have hi : i ≠ s := by intro e; simp [pick,e] at hp
    have hj : j = g i := by
      apply Classical.byContradiction; intro e; simp [pick,e] at hp
    subst j
    exact ⟨hi,rfl,(spec i).2 hi⟩
  refine ⟨s,g,hs,ho,(spec s).1 rfl,fun i hi => ?_,?_⟩
  · exact ⟨((spec i).2 hi).1,((spec i).2 hi).2.1⟩
  intro i j
  have one (i j : Fin d) : pick s g i j ≤ 1 := by unfold pick; grind
  have := one i j
  have := one j i
  unfold bill spill
  by_cases a : pick s g i j = 0
  · by_cases b : pick s g j i = 0
    · omega
    · have t := (task j i b).2.2.2.1
      rw [Xij_symm] at t; omega
  · obtain ⟨hi,_,ij,c,p⟩ := task i j a
    by_cases b : pick s g j i = 0
    · omega
    obtain ⟨hj,_,_,_,q⟩ := task j i b
    have := both_cost h ha ij (ho i hi) (ho j hj) (p hj) (q hi)
    omega

theorem Charged.total (u : Charged L s f) :
    sumI (fun i => sumI (loss L s f i)) + 4*(d-1) = 2*C L 2 := by
  have row (i) : (fun j => loss L s f i j + bill s f i j) = Xij L i := by
    funext j; have := u.budget i j; unfold loss; omega
  have e : (fun i => sumI (loss L s f i) + sumI (bill s f i)) =
      (fun i => sumI (Xij L i)) := by
    funext i; rw [← sumI_add,row]
  have a : sumI (fun i => sumI (bill s f i)) = 4*(d-1) := by
    change sumI (fun i => sumI (fun j => bill s f i j)) = 4*(d-1)
    simp only [bill,sumI_mul,sumI_add,← transpose (pick s f),amount]
    omega
  have b := congrArg sumI e
  rwa [sumI_add,a,sum_Xij] at b

theorem Charged.strays (u : Charged L s f) :
    sumI (fun i => sumI (spill s f i)) + 2*(d-1) ≤ C L 2 := by
  have h := sumI_mono (fun i => sumI_mono (fun j =>
    show spill s f i j + spill s f j i ≤ loss L s f i j by
      have := u.budget i j; unfold loss; omega))
  simp only [sumI_add,← transpose (spill s f)] at h
  have := u.total
  omega

theorem Charged.damage (u : Charged L s f) :
    sumI (bad L s f) + 4*(d-1) ≤ 2*C L 2 := by
  have e := sumI_mono (fun i => show bad L s f i ≤ sumI (loss L s f i) by
    unfold bad; split <;> omega)
  have := u.total
  omega

theorem Charged.clean (u : Charged L s f) (z : bad L s f i = 0) (hi : i ≠ s) :
    f i ≠ s ∧ f (f i) = i ∧ ∀ j, Xij L i j = if j = f i then 4 else 0 := by
  have hz : sumI (loss L s f i) = 0 := by unfold bad at z; split at z <;> omega
  have pair (j) : Xij L i j = bill s f i j ∧ pick s f j i = pick s f i j := by
    have e := sumI_ge (loss L s f i) j
    have b := u.budget i j
    rw [hz] at e
    unfold loss at e
    unfold spill at b
    omega
  have e := (pair (f i)).2
  have p : pick s f (f i) i = 1 := by rw [e]; simp [pick,hi]
  have g : f i ≠ s := by intro a; simp [pick,a] at p
  have r : f (f i) = i := by
    by_cases a : i = f (f i)
    · exact a.symm
    simp [pick,g,a] at p
  refine ⟨g,r,fun j => ?_⟩
  rw [(pair j).1,bill,(pair j).2]
  by_cases a : j = f i <;> simp [pick,hi,a]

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

theorem Charged.cap (u : Charged L s f) (ij : i ≠ j) :
    Xij L i j + 2*(d-1) ≤ bill s f i j + C L 2 := by
  have a := two_terms (fun k => sumI (loss L s f k)) ij
  have b := sumI_ge (loss L s f i) j
  have c := sumI_ge (loss L s f j) i
  have := u.total
  change Xij L i j - bill s f i j ≤ sumI (loss L s f i) at b
  change Xij L j i - bill s f j i ≤ sumI (loss L s f j) at c
  rw [Xij_symm L j i] at c
  unfold bill at b c ⊢
  omega

theorem Charged.column (u : Charged L s f) (ij : i ≠ j) :
    Xi L j + Xij L i j + 2*(d-1) ≤ C L 2 + 5 := by
  have b := u.cap ij
  have one (i j : Fin d) : pick s f i j ≤ 1 := by unfold pick; grind
  have := one i j
  have := one j i
  unfold bill at b
  by_cases h : j=s
  · have : pick s f j i = 0 := by simp [pick,h]
    have : Xi L j = 3 := h.symm ▸ u.centre
    omega
  rw [u.off j h]
  omega

end Ternary.Birch
