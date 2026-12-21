import Ternary.RingCode
import Ternary.RingBudgetFarPay

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

variable {f : Fin 5 → Fin d} {r s : Fin 5} {y : Window d}
variable {a : Fin 6} {M : Fin 5 → Fin 5}

private theorem pairMatch (A B : Fin 5 → Fin 5)
    (p : 2 ≤ val1 (A 0) (B 0) + val1 (A 1) (B 1) + val1 (A 2) (B 2) +
       val1 (A 3) (B 3) + val1 (A 4) (B 4)) :
    ∃ i j, i ≠ j ∧ A i=B i ∧ A j=B j := by
  obtain ⟨i,e⟩ : ∃ i, A i=B i := by
    apply Classical.byContradiction;intro no
    have z (i) : A i ≠ B i := fun q => no ⟨i,q⟩
    simp [val1,z] at p
  apply Classical.byContradiction;intro no
  have l (j) : val1 (A j) (B j) ≤ if j=i then 1 else 0 := by
    unfold val1
    split <;> split <;> first | decide | exact (no ⟨i,j,by grind,e,by assumption⟩).elim
  have u := sumI_mono l
  rw [sumI_delta] at u
  change val1 (A 0) (B 0) + (val1 (A 1) (B 1) + (val1 (A 2) (B 2) +
       (val1 (A 3) (B 3) + (val1 (A 4) (B 4) + 0)))) ≤ 1 at u
  omega

theorem positive22 {Y : Fin 6 → Window d} (h : Peak L x b c) (w : Wheel L x b f)
    (p : ∀ a, Plot x b c f (digits a) (Y a))
    (m : ∀ i, M i ≠ 4 → CodeAt L x b c (rot f i) (M i))
    (q : test a (M 0) (M 1) (M 2) (M 3) (M 4) ≠ 0) :
    4 ≤ count L (Y a) := by
  have get (i) (e : M i = desired a i) := code_mark h w (p a) (r:=i)
    (e ▸ m i (by rw [e]; unfold desired hitCode; split <;> split <;> decide))
  have three (e : M 1 = desired a 1) (l : M 3 = desired a 3) (n : M 4 = desired a 4) :
      4 ≤ count L (Y a) := by
    obtain ⟨t,b1,mt⟩ := get 1 e
    obtain ⟨u,b2,mu⟩ := get 3 l
    obtain ⟨v,b3,mv⟩ := get 4 n
    exact triple4 h.cov mt mu mv (b1.diff w b2 (by decide))
      (b1.diff w b3 (by decide)) (b2.diff w b3 (by decide))
  unfold test at q
  split at q
  · subst a;split at q <;> try contradiction
    rename_i eq; exact three eq.1 eq.2.1 eq.2.2
  rename_i na
  split at q
  · subst a;split at q <;> try contradiction
    rename_i eq; exact three eq.1 eq.2.1 eq.2.2
  rename_i nb
  split at q <;> try contradiction
  rename_i n
  obtain ⟨i,j,ne,u,v⟩ := pairMatch M (desired a) n
  obtain ⟨t,bt,mt⟩ := get i u
  obtain ⟨s,bs,ms⟩ := get j v
  obtain ⟨e,me,old⟩ := extraSeed h w p na nb
  exact triple4 h.cov mt ms me (bt.diff w bs ne) (old i t bt) (old j s bs)

theorem Wheel.all (h : Peak L x b c) (w : Wheel L x b f)
    (i : Fin d) (hi : Gold L i x) : ∃ r, f r = i := by
  let I (j : Fin d) := fun r => if j=f r then 1 else 0
  have le (j) : I j 0 + I j 1 + I j 2 + I j 3 + I j 4 ≤ g L x j := by
    by_cases E : ∃ r, j=f r
    · obtain ⟨r,rfl⟩ := E
      have u (i j) : f i=f j ↔ i=j := ⟨w.inj i j,congrArg f⟩
      simp only [I,g,w.gold,u,ite_true]
      rcases fiveCases r with rfl|rfl|rfl|rfl|rfl <;> decide
    have ne (r) : j ≠ f r := fun q => E ⟨r,q⟩
    simp [I,ne]
  have eq := full_sum le (by
    simp only [I,sumI_add,sumI_delta]
    exact h.five.symm) i
  apply Classical.byContradiction;intro no
  have ne (r) : i ≠ f r := fun q => no ⟨r,q.symm⟩
  simp [g,hi,I,ne] at eq

private theorem ordinary (s : Side) (u : Cut) (p : isPair s = 1) (m : edge s u = 1) :
    u ≠ none ∧ switch s u ≠ none ∧ u ≠ switch s u := by
  cases s <;> try contradiction
  cases u <;> decide +revert +kernel

theorem far22 (h : Peak L x b c) (w : Wheel L x b f) (p : Plot x b c f (digits a) y) :
    Purse.Far L x y := by
  intro i;constructor
  · intro hi
    obtain ⟨r,rfl⟩ := w.all h i hi
    obtain ⟨pb,pc,_⟩ := h.pair.sides h.cov (step_gold hi)
    rw [p.1];rcases digitNZ a r with e|e
    · rw [e];exact ordinary _ _ pb (at_side h.pair.2.1 _)
    rw [e];exact ordinary _ _ pc (at_side h.pair.2.2.1 _)
  intro no;exact p.2 _ (fun r e => no (e.symm ▸ w.gold r))

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
