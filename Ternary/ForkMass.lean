import Ternary.ForkCountGap

/-! Each productive line accounts for three positive incidences.
Remove the distinct blocked lines and quantify where the remaining
incidences can go. -/
namespace Ternary.Active.Refine.Cascade.ForkCount
open Lower Chart Outer
open scoped Classical
variable {d : Nat} {L : List (Box d)} {x : Window d}

noncomputable def rest (L : List (Box d)) (x : Window d) :=
  deg L x * emptyAt L x - marked L x

noncomputable def elsewhere (L : List (Box d)) (x : Window d) :=
  occupied L x - lit L x

theorem deg_cap (five : Five L) (x : Window d) : deg L x ≤ 5 := by
  by_cases z : deg L x = 0
  · omega
  obtain ⟨i,p⟩ := some_live (A:=fun _ => True) z
  have a := (bounds p).2
  rw [show band L (fun _ => True) i = component L i from by funext j; simp [band]] at a
  exact Nat.le_trans a (five i)

theorem rest_eq (L : List (Box d)) (x : Window d) :
    rest L x + marked L x = deg L x * emptyAt L x := by
  apply Nat.sub_add_cancel
  unfold marked
  split
  · rename_i a
    obtain ⟨i,q⟩ := a
    obtain ⟨z,p,_⟩ := first q
    rw [show emptyAt L x = 1 by simp [emptyAt,z],Nat.mul_one]
    exact (bounds p).1
  exact Nat.zero_le _

theorem untouched (L : List (Box d)) (x : Window d) :
    elsewhere L x + lit L x = occupied L x := by
  apply Nat.sub_add_cancel
  by_cases e : count L x = 0 <;> simp [occupied,lit,meet,e] <;> split <;> omega

theorem conservation (cov : Double L) :
    subtotal (deg L) (occupied L) = 3 * subtotal (deg L) (emptyAt L) := by
  let X (_ : Fin d) := True
  have line (i : Fin d) :
      census 1 1 (fun y => bit L X y i * occupied L y) =
      3 * census 1 1 (fun y => bit L X y i * emptyAt L y) := by
    let P y := bit L X y i * occupied L y
    let Z y := bit L X y i * emptyAt L y
    have e (y) : allAt i P y = 3 * allAt i Z y := by
      by_cases p : Live L X i y
      · have h := only_one cov p
        have s (u) : occupied L u + emptyAt L u = 1 := by
          unfold occupied emptyAt; split <;> decide
        have := s (put y i none); have := s (put y i (some 0))
        have := s (put y i (some 1)); have := s (put y i (some 2))
        simp only [P,Z,allAt,sum4,sum3,owner,bit,moved p,ite_true,Nat.one_mul,Nat.mul_one] at h ⊢
        omega
      have n (u : Cut) : ¬ Live L X i (put y i u) := by
        intro a
        have h := moved a (axis y i)
        rw [put_twice,put_back] at h
        exact p h
      simp [P,Z,allAt,sum4,sum3,bit,n]
    have q := congrArg (census 1 1) (funext e)
    rw [average,census_mul,average] at q
    change census 1 1 P = 3 * census 1 1 Z
    omega
  have q := congrArg sumI (funext line)
  rw [sumI_mul,←census_sumI 1 1 (fun i y => bit L X y i * occupied L y),
    ←census_sumI 1 1 (fun i y => bit L X y i * emptyAt L y)] at q
  unfold subtotal deg degree
  simpa only [Nat.mul_comm _ (occupied L _),Nat.mul_comm _ (emptyAt L _),sumI_mul,X] using q

theorem spill (cov : Double L) (five : Five L) :
    15 * census 1 1 (rest L) ≤
      2 * census 1 1 (gap L) + 25 * census 1 1 (elsewhere L) := by
  have per (y) : 5 * (deg L y * occupied L y) ≤
      5 * meet L y + (2 * gap L y + 25 * elsewhere L y) := by
    have a := deg_cap five y
    have b := meet_bound cov y
    have v := untouched L y
    have o : occupied L y ≤ 1 := by unfold occupied; split <;> decide
    by_cases h : occupied L y = 0
    · rw [h,Nat.mul_zero,Nat.mul_zero]; omega
    rw [show occupied L y = 1 by omega,Nat.mul_one]
    have small : meet L y ≤ 5 := Nat.le_trans b a
    rcases (show meet L y=0 ∨ meet L y=1 ∨ meet L y=2 ∨ meet L y=3 ∨
        meet L y=4 ∨ meet L y=5 by omega)
      with m|m|m|m|m|m <;> simp [gap,lit,m] at v ⊢ <;> omega
  have q := census_mono 1 1 per
  simp only [census_mul,census_add] at q
  have h := conservation cov
  have k := congrArg (census 1 1) (funext (rest_eq L))
  rw [census_add] at k
  unfold subtotal at h
  have e := (moments cov five).1
  omega

end Ternary.Active.Refine.Cascade.ForkCount
