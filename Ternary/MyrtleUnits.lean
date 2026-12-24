import Ternary.MyrtlePrices

/-! Aggregating ordered votes exactly, also for a varying centre. -/
namespace Ternary.Myrtle
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

def quiet (L : List (Box d)) (i : Fin d) := if Xi L i = 0 then 1 else 0
def loud (L : List (Box d)) (i : Fin d) := if Xi L i = 0 then 0 else 1
def blanks (L : List (Box d)) := sumI (quiet L)
def axes (L : List (Box d)) := sumI (loud L)

theorem sumOne (d : Nat) : sumI (fun _ : Fin d => 1) = d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [sumI,ih]; omega

theorem partition (L : List (Box d)) : blanks L + axes L = d := by
  unfold blanks axes
  rw [← sumI_add]
  refine Eq.trans ?_ (sumOne d)
  apply congrArg sumI; funext i; unfold quiet loud; split <;> rfl

theorem Base.nonzero (H : Base L) (hi : Xi L i = 0) (j : Fin d) :
    Xi L j = 0 ∨ Xi L j = 3 ∨ Xi L j = 6 ∨ Xi L j = 9 := by
  by_cases t : i=j
  · subst j; exact .inl hi
  have p := H.columns t
  unfold sum3 at p
  have := H.ytype hi j 0
  have := H.ytype hi j 1
  have := H.ytype hi j 2
  omega

theorem has_blank (z : 0 < blanks L) : ∃ i, Xi L i = 0 := by
  apply Classical.byContradiction; intro e
  have q (i) : quiet L i = 0 := by
    have p : Xi L i ≠ 0 := fun t => e ⟨i,t⟩
    simp [quiet,p]
  have e0 : quiet L = fun _ => 0 := funext q
  rw [blanks,e0,sumI_zero] at z
  contradiction

theorem Base.axis_bound (H : Base L) (z : 0 < blanks L) : 3*axes L ≤ C L 1 := by
  obtain ⟨i,hi⟩ := has_blank z
  unfold axes
  rw [← sum_Xi,← sumI_mul]
  apply sumI_mono; intro j
  have e := H.nonzero hi j
  unfold loud; split <;> omega

theorem axis_upper (L : List (Box d)) : axes L ≤ C L 1 := by
  rw [← sum_Xi]; apply sumI_mono; intro j
  unfold loud; split <;> omega

theorem axis_lower (L : List (Box d)) (pos : 0 < C L 1) : 0 < axes L := by
  obtain ⟨j,hj⟩ : ∃ j, Xi L j ≠ 0 := by
    apply Classical.byContradiction; intro z
    have e : Xi L = fun _ => 0 := by
      funext j; exact Classical.byContradiction fun a => z ⟨j,a⟩
    rw [← sum_Xi,e,sumI_zero] at pos
    contradiction
  have e := sumI_ge (loud L) j
  simp only [loud,hj,ite_false] at e
  exact e

theorem axis_single (h : axes L = 1) (j : Fin d) :
    Xi L j = 0 ∨ Xi L j = C L 1 := by
  by_cases a : Xi L j = 0
  · exact .inl a
  have b (i) (ne : i ≠ j) : Xi L i = 0 := by
    have c := sum_two_le (loud L) ne
    unfold axes at h
    rw [h] at c
    unfold loud at c; grind
  have z : Xi L = fun i => Xi L j * (if i=j then 1 else 0) := by
    funext i; by_cases e : i=j
    · simp [e]
    simp [e,b i e]
  have e := sum_Xi L
  rw [z,sumI_mul,sumI_delta,Nat.mul_one] at e
  exact .inr e

theorem issue (L : List (Box d)) (f : Plan d) (i j : Fin d) (v : Z) :
    sumI (fun k => mark L f i j k v) =
      if Xi L i = 0 ∧ i ≠ j ∧ Y L i j v = 0 then 1 else 0 := by
  by_cases e : Xi L i = 0 ∧ i ≠ j ∧ Y L i j v = 0
  · simp [mark,e,sumI_delta]
  simp only [mark,e,ite_false,sumI_zero]

theorem Base.bill (H : Base L) (f : Plan d) (a : Xi L i = 0) (j : Fin d) :
    3*sumI (bids L f i j) + Xi L j + 9*(if j=i then 1 else 0) = 9 := by
  by_cases ij : i=j
  · subst j; unfold bids; simp [sum3,mark,a,sumI_zero]
  have p (v) : 3*sumI (fun k => mark L f i j k v) + Y L i j v = 3 := by
    rw [issue]; have := H.ytype a j v; split <;> grind
  have := p 0
  have := p 1
  have := p 2
  have e := H.columns ij
  unfold sum3 at e
  unfold bids sum3
  simp only [sumI_add,Ne.symm ij,ite_false]; omega

theorem Base.split (H : Base L) (f : Plan d) (a : Xi L i = 0) (j : Fin d) :
    3*sumI (premium L f i j) + Xi L j = 9*loud L j := by
  unfold premium
  by_cases e : Xi L j = 0
  · simp [e,loud,sumI_zero]
  have ij : j ≠ i := by intro t; rw [t,a] at e; contradiction
  simpa [e,loud,ij] using H.bill f a j

theorem Base.all_votes (H : Base L) (f : Plan d) :
    3 * sumT (bids L f) = blanks L * (9*d - (9 + C L 1)) := by
  have p (i) : 3 * sumI (fun j => sumI (bids L f i j)) =
      (9*d - (9 + C L 1)) * quiet L i := by
    by_cases a : Xi L i = 0
    · have e := congrArg sumI (funext (H.bill f a))
      have z : sumI (fun _ : Fin d => 9) = 9*d := by
        refine Eq.trans ?_ (congrArg (9 * ·) (sumOne d))
        rw [← sumI_mul]
      rw [sumI_add,sumI_add,sumI_mul,sumI_mul,sum_Xi,sumI_delta,z] at e
      simp only [quiet,a,ite_true,Nat.mul_one]; omega
    have ne (j) : bids L f i j = fun _ => 0 := funext (dead f a j)
    simp [quiet,a,ne,sumI_zero]
  have q := congrArg sumI (funext p)
  rw [sumI_mul,sumI_mul,Nat.mul_comm _ (sumI (quiet L))] at q
  exact q

theorem Base.all_premiums (H : Base L) (f : Plan d) :
    3 * sumT (premium L f) = blanks L * (9*axes L - C L 1) := by
  have p (i) : 3 * sumI (fun j => sumI (premium L f i j)) =
      (9*axes L - C L 1) * quiet L i := by
    by_cases a : Xi L i = 0
    · have e := congrArg sumI (funext (H.split f a))
      rw [sumI_add,sumI_mul,sumI_mul,sum_Xi] at e
      simp only [quiet,a,ite_true,Nat.mul_one,axes]; omega
    unfold premium
    simp [quiet,a,dead f a,sumI_zero]
  have q := congrArg sumI (funext p)
  rw [sumI_mul,sumI_mul,Nat.mul_comm _ (sumI (quiet L))] at q
  exact q

end Ternary.Myrtle
