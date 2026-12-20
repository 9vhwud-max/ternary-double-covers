import Ternary.ActiveSuffix

/-!
# Pure strained lines

A positive window with exactly one least-ranked odd axis has spare
capacity, even when that axis itself was discarded. Routing at a later
rank absorbs all strained zeros with more than one odd field.
-/

namespace Ternary.Active.Refine
open Lower Chart
variable {d : Nat} {L : List (Box d)} {i : Fin d} {c : Window d}

def pure (L : List (Box d)) (i : Fin d) (c : Window d) :=
  strained L i c ∧ axis c i = none ∧ ∀ j, field L j c % 2 = 1 → j=i

noncomputable def pureFlag (L : List (Box d)) (i : Fin d) (c : Window d) : Nat := by
  classical
  exact if pure L i c then 1 else 0

noncomputable def pureCount (L : List (Box d)) :=
  census 1 1 (fun c => sumI (fun i => pureFlag L i c))

theorem late_single (L : List (Box d)) (c : Window d) :
    occupied L c * late L c ≤ single L c := by
  classical
  by_cases z : count L c = 0
  · simp [occupied,z]
  by_cases le : Late L c
  · obtain ⟨i,hi,one,_⟩ := le
    have up : crowd L c ≤ 1 := by
      rw [←one]
      change sumI (vote L c) ≤
        sumI (fun j => if rank L j = rank L i then field L j c % 2 else 0)
      apply sumI_mono
      intro j
      by_cases hj : serves L j c
      · have eq := Nat.le_antisymm (hj.1.2 i hi.1) (hi.2 j hj.1.1)
        simp [vote,hj,eq,hj.1.1]
      · simp [vote,hj]
    have z' : 0 < count L c := by omega
    simp [single,up,z',occupied,z,late]
    split <;> omega
  simp [late,le]

theorem pure_of_early (h : Double L) (w : Five L) (s : strained L i c)
    (early : ¬ Late L c) : pure L i c := by
  have selected_i := s.1.1
  have one : many L (rank L) i c = 1 := by
    change sumI (fun j => if rank L j = rank L i then field L j c % 2 else 0) = 1
    have he : (fun j => if rank L j = rank L i then field L j c % 2 else 0) =
        (fun j => if j=i then 1 else 0) := by
      funext j
      by_cases eq : j=i
      · subst j; simp [selected_i.1]
      by_cases e : rank L j = rank L i
      · have ev := (rivalry w s (Ne.symm eq) (same_component e.symm)).1
        simp [eq,e,ev]
      · simp [e,eq]
    rw [he,sumI_delta]
  have only_axis (j) (hj : field L j c % 2 = 1) : j=i := by
    by_cases e : j=i
    · exact e
    rcases Nat.eq_or_lt_of_le (selected_i.2 j hj) with eq|lt
    · have ev := (rivalry w s (Ne.symm e) (same_component eq)).1
      omega
    · exact (early ⟨i,selected_i,one,j,hj,lt⟩).elim
  refine ⟨s,?_,only_axis⟩
  apply Classical.byContradiction
  intro no
  have ht (j) : term L c j % 2 = (0:Nat)%2 := by
    by_cases e : j=i
    · subst j; simp [term,no]
    have : field L j c % 2 ≠ 1 := fun odd => e (only_axis j odd)
    unfold term; split <;> omega
  have zero : carry L c = 0 := by
    have := mod_sum (g:=fun _ => 0) ht
    rw [sumI_zero] at this
    exact this
  have hc : count L c % 4 + 2*carry L c = 2 := carry_formula h c
  rw [s.2.1,zero] at hc
  contradiction

private theorem split_flag (h : Double L) (w : Five L) (c : Window d) :
    sumI (fun i => flag L i c) + occupied L c * late L c ≤
      sumI (fun i => pureFlag L i c) + late L c := by
  classical
  by_cases hl : Late L c
  · have b := flag_sum L c
    simp only [late,ite_eq_left hl,Nat.mul_one]
    by_cases hz : count L c = 0 <;> simp [emptyAt,occupied,hz] at b ⊢ <;> omega
  have he (i : Fin d) : flag L i c ≤ pureFlag L i c := by
    by_cases hs : strained L i c
    · simp [flag,hs,pureFlag,pure_of_early h w hs hl]
    · simp [flag,hs]
  simpa [late,hl] using sumI_mono he

theorem star_bound (h : Double L) (w : Five L) :
    54*4^d + 7*census 1 1 (single L) ≤ 54*(2^d * L.length) + 9*pureCount L := by
  have a := census_mono 1 1 (split_flag h w)
  rw [census_add,census_add] at a
  change strainCount L + census 1 1 (fun c => occupied L c * late L c) ≤
    pureCount L + census 1 1 (late L) at a
  have b := census_mono 1 1 (late_single L)
  have l := late_occupied h w
  have s := slack_bound h w
  omega

theorem exists_pure (h : Double L) (w : Five L) (small : L.length < 2^d) :
    ∃ c i, pure L i c := by
  classical
  apply Classical.byContradiction
  intro no
  have zero (c : Window d) (i : Fin d) : pureFlag L i c = 0 :=
    ite_eq_right (fun h => no ⟨c,i,h⟩)
  have z : pureCount L = 0 := by
    simp [pureCount,zero,sumI_zero,census_const]
  have hs := star_bound h w
  have ht := Nat.mul_lt_mul_of_pos_left small (Nat.pow_pos (show 0<2 by decide) (n:=d))
  rw [← Nat.mul_pow] at ht
  change 2^d * L.length < 4^d at ht
  omega

end Ternary.Active.Refine
