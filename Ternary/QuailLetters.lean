import Ternary.QuailCenter

/-! An axis of tight letters admits no incoming arrow from another blank. -/
namespace Ternary.Quail
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle Hazel

variable {d : Nat} {L : List (Box d)} {s i j k : Fin d} {o : Fin d → Z}
variable {n : Nat} {A : List (Box (n+1))}

variable {u i' j' : Fin (n+1)} {g : Fin (n+1) → Z}

def minimum (B : List (Box n)) := 18*(2*n-1) + 6*C B 0

def clean (A : List (Box (n+1))) (j : Fin (n+1)) :=
  ∀ w, fee (restrictList A j w) = minimum (restrictList A j w)

theorem basic (hd : 6 ≤ n) (ev : n%2=0) (H : Hub A u g) :
    Ibis.Each A (fun B => minimum B ≤ fee B) := by
  intro i w
  unfold minimum
  by_cases t : i = u
  · subst i
    rw [center_two H]
    exact (paid_fee hd ev (restrict_double H.double u w) (center_two H w)).1
  · rw [blank_zero H i t]; exact even_fee hd ev (restrict_double H.double i w)

theorem clean_profile (hd : 6 ≤ n) (H : Hub A u g) (a : j' ≠ u)
    (e : clean A j') (w : Z) :
    C (restrictList A j' w) 1 = 3 ∨
    C (restrictList A j' w) 1 = 9 ∧ C (restrictList A j' w) 2 = 0 := by
  have p := e w
  have r := blank_zero H j' a w
  simp only [minimum,r,Nat.mul_zero,Nat.add_zero] at p
  exact Quail.free_eq hd (restrict_double H.double j' w) r p

theorem clean_column (hd : 6 ≤ n) (H : Hub A u g) (ij : i' ≠ j')
    (b : j' ≠ u) (e : clean A j') (w : Z) :
    Y A j' i' w % 3 = 0 ∧ Y A j' i' w ≤ 9 := by
  obtain ⟨k,hk⟩ := two_cut A j' i' ij.symm w
  rw [hk]
  have r := blank_zero H j' b w
  have t := restrict_double H.double j' w
  rcases clean_profile hd H b e w with h|⟨h,c⟩
  · obtain ⟨l,hl,u⟩ := star t r h
    by_cases q : k = l
    · subst k; rw [hl]; decide
    · rw [u k q]; decide
  · have T : Base (restrictList A j' w) := ⟨t,c,by omega⟩
    obtain ⟨l,hl⟩ := has_blank (T.enough (by omega))
    have := T.nonzero hl k
    omega

theorem clean_light (hd : 6 ≤ n) (H : Hub A u g) (b : j' ≠ u)
    (e : clean A j') (z : 13 ≤ C A 2) (i : Fin (n+1)) :
    ∃ w, Y A j' i w ≤ 3 := by
  apply Classical.byContradiction; intro q
  have p (w : Z) : C (restrictList A j' w) 1 = 9 ∧ C (restrictList A j' w) 2 = 0 := by
    rcases clean_profile hd H b e w with h|t
    · apply False.elim; apply q; refine ⟨w,?_⟩
      rw [← h,← sumY]; exact sumI_ge (fun i => Y A j' i w) i
    · exact t
  have r := incidence A j'
  rw [H.rest j' b,H.lines] at r
  simp only [sum3] at r
  have := p 0; have := p 1; have := p 2
  omega

theorem clean_closed (hd : 6 ≤ n) (H : Hub A u g) (ij : i' ≠ j') (a : i' ≠ u)
    (b : j' ≠ u) (e : clean A j') (z : 13 ≤ C A 2) : ¬ arrow A i' j' :=
  incoming H ij a b (clean_column hd H ij b e) (clean_light hd H b e z i')

end Ternary.Quail
