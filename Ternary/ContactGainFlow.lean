import Ternary.ContactGain
import Ternary.ContactMoment

namespace Ternary.Active.Refine.Foot.Offset.Toll.Contact
open Chart Lower Corner Cascade
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}

theorem defect (h : Double L) (w : Five L) (s : Island L K a i) :
    2*census 1 1 (F L K) ≤ 3*subtotal K (spare L) ∧
    2*subtotal K (emptyAt L) ≤ 2*T L K + subtotal K (spare L) := by
  have flow : census 1 1 (fun x => K x * occupied L x * crowd L x) =
      3*census 1 1 (fun x => K x * emptyAt L x * crowd L x) := by
    have row (x) (j) : allAt j K x * vote L x j = 4*K x * vote L x j := by
      by_cases p : serves L j x
      · simp only [allAt,sum4,sum3,s.closed x j p]
        rw [show K x + (K x + K x + K x) = 4*K x by omega]
      simp [vote,p]
    have eq : contactsAt L K = fun x => 4 * (K x * emptyAt L x * crowd L x) := by
      funext x; simp only [contactsAt,row,sumI_mul,crowd]; ac_rfl
    have y := collect h K
    rw [eq,census_mul] at y
    have g (x) : K x * crowd L x =
        K x * occupied L x * crowd L x + K x * emptyAt L x * crowd L x := by
      unfold occupied emptyAt; split <;> simp
    rw [funext g,census_add] at y; omega
  have r (x) : 2*(K x * emptyAt L x) ≤ 2*(K x * emptyAt L x * crowd L x) ∧
      2*(K x * emptyAt L x * crowd L x) ≤ 2*sumI (fun j => mark L K j x) + K x * spare L x := by
    by_cases k : K x = 0
    · simp [k]
    have n : K x = 1 := by have := s.binary x; omega
    by_cases z : count L x = 0
    · obtain ⟨j,g⟩ := live_at h z
      have sz := crowd_size w g
      simp only [emptyAt,z,ite_true,n,Nat.one_mul]
      by_cases e : spare L x < 10
      · obtain ⟨p,b⟩ := pure_of_small z g e
        have one := p.1.2.2.1
        by_cases q : spare L x < 2
        · have a : mark L K j x = 1 := ite_eq_left ⟨k,p,by omega⟩
          have m := sumI_ge (fun u => mark L K u x) j
          rw [a] at m; omega
        omega
      omega
    simp [emptyAt,z]
  have n := census_mono 1 1 (fun x => (r x).1)
  have m := census_mono 1 1 (fun x => (r x).2)
  have a := congrArg (census 1 1) (funext (total s))
  rw [census_add,(tally (K:=K) w).1,flow] at a
  rw [census_mul,census_add,census_mul,census_sumI 1 1 (mark L K)] at m
  rw [census_mul,census_mul] at n
  unfold subtotal T at *; omega

private theorem ternary_mask (g : Fin d → Nat) (s : Fin d → Cut)
    (K : Window d → Nat) (cap : ∀ x, K x ≤ 2)
    (loc : ∀ x, K x ≠ 0 → ∀ k, if g k = 0 then axis x k = s k else axis x k ≠ none) :
    census 1 1 K ≤ 3 ^ sumI g * 2 := by
  induction d with
  | zero => exact cap ()
  | succ n ih =>
    let P (x : Window n) := max (max (K (none,x)) (K (some 0,x)))
      (max (K (some 1,x)) (K (some 2,x)))
    have small (x : Window n) : P x ≤ 2 := by
      have := cap (none,x); have := cap (some 0,x)
      have := cap (some 1,x); have := cap (some 2,x)
      unfold P; omega
    have sub (x : Window n) (p : P x ≠ 0) (k : Fin n) :
        if g k.succ = 0 then axis x k = s k.succ else axis x k ≠ none := by
      obtain ⟨u,b⟩ : ∃ u : Cut, K (u,x) ≠ 0 := by
        apply Classical.byContradiction
        intro a
        have z (u : Cut) : K (u,x) = 0 := Classical.byContradiction fun q => a ⟨u,q⟩
        simp [P,z] at p
      exact loc (u,x) b k.succ
    have t := ih (fun k => g k.succ) (fun k => s k.succ) P small sub
    rw [sumI,Nat.pow_add,Nat.mul_assoc,census]
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ t)
    rw [←census_mul]
    apply census_mono
    intro x
    by_cases h : g 0 = 0
    · have fixed (u : Cut) : u ≠ s 0 → K (u,x) = 0 := by
        intro n
        apply Classical.byContradiction
        intro b
        have a := loc (u,x) b 0
        rw [ite_eq_left h] at a
        exact n a
      have h0 := fixed none; have h1 := fixed (some 0)
      have h2 := fixed (some 1); have h3 := fixed (some 2)
      rw [h,Nat.pow_zero,Nat.one_mul]
      unfold P
      cases hs : s 0 with
      | none => simp [hs] at h1 h2 h3; omega
      | some v =>
        rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with e|e|e <;> subst v <;>
          simp [hs] at h0 h1 h2 h3 <;> omega
    have z : K (none,x) = 0 := by
      apply Classical.byContradiction
      intro b
      have a := loc (none,x) b 0
      rw [ite_eq_right h] at a
      exact a rfl
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (show 3 ≤ 3^(g 0) from
      Nat.pow_le_pow_right (show 0<3 by decide) (show 1 ≤ g 0 by omega)))
    unfold P; omega


private theorem join (f : Path L i j) (g : Path L j k) : Path L i k := by
  induction g with
  | nil => exact f
  | step _ e ih => exact .step ih e

private theorem rank_le (g : Path L i j) : rank L i ≤ rank L j := by
  induction g with
  | nil => exact Nat.le_refl _
  | step _ q ih => exact Nat.le_trans ih (ordered _ _ q)


theorem rank_eq (m : component L i k ≠ 0) : rank L i = rank L k := by
  have a : Path L i k ∧ Path L k i := by
    unfold component at m; split at m
    · assumption
    contradiction
  exact Nat.le_antisymm (rank_le a.1) (rank_le a.2)

def base (L : List (Box d)) (i : Fin d) (a x : Window d) : Prop :=
  ∀ j, if component L i j = 0 then axis x j = axis a j else axis x j ≠ none

noncomputable def omegaV (L : List (Box d)) (i : Fin d) (a x : Window d) :=
  if base L i a x then 1 else 0

theorem vol (a : Window d) (w : Five L) (i) : census 1 1 (omegaV L i a) ≤ 243 := by
  have e := ternary_mask (component L i) (axis a) (fun x => 2*omegaV L i a x)
    (by intro x; unfold omegaV; split <;> decide) (by
      intro x n; unfold omegaV at n; split at n
      · assumption
      omega)
  rw [census_mul] at e
  have u : 3 ^ sumI (component L i) ≤ 243 := Nat.pow_le_pow_right (by decide) (w i)
  omega

theorem relation (s : Island L K a i) (e : edge L K j x ≠ 0) :
    rank L j = rank L i ∧ component L i j = 1 ∧ 5 ≤ sumI (component L i) := by
  obtain ⟨n,g,p,_⟩ := top_edge s e
  have r := (fixed_outside s.direction (s.connected x (by omega))).2 j g
  refine ⟨r,ite_eq_left (same_component r.symm),?_⟩
  have q := competitors _ p.1.1.1
  rw [p.1.1.2.2.2.1] at q
  have same : component L j = component L i := by
    funext l
    have b := same_component r
    have y : (Path L j l ∧ Path L l j) ↔ (Path L i l ∧ Path L l i) :=
      ⟨fun h => ⟨join b.2 h.1,join h.2 b.1⟩,fun h => ⟨join b.1 h.1,join h.2 b.2⟩⟩
    simp only [component,y]
  rw [same] at q; omega

end Ternary.Active.Refine.Foot.Offset.Toll.Contact
