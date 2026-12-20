import Ternary.PressureFive

/-! Integer contact moments. No upper bound on the component size
is needed for the identity. The integrated inequality retains the cost
of deviations from two adjacent degrees at positive positions. -/
namespace Ternary.Active.Refine
open Lower Chart
variable {d : Nat} {L : List (Box d)}

noncomputable def contactsAt (L : List (Box d)) (f : Window d → Nat) (c : Window d) :=
  emptyAt L c * sumI (fun i => allAt i f c * vote L c i)

private theorem sendBack (h : Double L) (i : Fin d) (c : Window d) :
    allAt i (fun v => emptyAt L v * vote L v i) c = vote L c i := by
  have he (u : Cut) : vote L (put c i u) i = vote L c i := by
    have a : serves L i (put c i u) ↔ serves L i c :=
      ⟨fun p => by simpa only [put_twice,put_back] using keep p (axis c i),fun p => keep p u⟩
    by_cases e : serves L i c
    · simp [vote,a.mpr e,e]
    simp [vote,mt a.mp e,e]
  have eq : allAt i (fun v => emptyAt L v * vote L v i) c =
      allAt i (emptyAt L) c * vote L c i := by
    simp only [allAt,sum4,sum3,he,Nat.add_mul]
  rw [eq]
  by_cases hi : serves L i c
  · obtain ⟨a,ha⟩ := hi.2
    have up := odd_unique h i c hi.1.1
    obtain ⟨_,_,_,_,_,e⟩ := arrange (fun _ => 0) a
    have ee := e (fun u => emptyAt L (put c i u))
    have low : 1 ≤ allAt i (emptyAt L) c := by
      unfold allAt; rw [←ee]; simp only [emptyAt,ha,ite_true]; omega
    rw [Nat.le_antisymm up low,Nat.one_mul]
  simp [vote,hi]

theorem collect (h : Double L) (f : Window d → Nat) :
    census 1 1 (contactsAt L f) = census 1 1 (fun c => f c * crowd L c) := by
  let pay (i : Fin d) (c : Window d) := emptyAt L c * vote L c i
  have e (i : Fin d) : census 1 1 (fun c => f c * vote L c i) =
      census 1 1 (fun c => pay i c * allAt i f c) := by
    rw [← line_swap i f (pay i)]
    simp only [pay,sendBack h]
  have u := congrArg sumI (funext e)
  rw [← census_sumI 1 1 (fun i c => f c * vote L c i),
      ← census_sumI 1 1 (fun i c => pay i c * allAt i f c)] at u
  have v (c : Window d) (i : Fin d) :
      pay i c * allAt i f c = emptyAt L c * (allAt i f c * vote L c i) := by
    unfold pay; ac_rfl
  simp only [v,sumI_mul] at u
  exact u.symm

theorem flow (h : Double L) :
    census 1 1 (fun c => occupied L c * crowd L c) =
    3 * census 1 1 (fun c => emptyAt L c * crowd L c) := by
  have eq : contactsAt L (fun _ => 1) = fun c => 4 * (emptyAt L c * crowd L c) := by
    funext c
    simp only [contactsAt,allAt,sum4,sum3,sumI_mul,crowd]
    rw [Nat.mul_left_comm]
  have a := collect h (fun _ => 1)
  rw [eq,census_mul] at a
  have b : (fun c => 1 * crowd L c) =
      fun c => occupied L c * crowd L c + emptyAt L c * crowd L c := by
    funext c; unfold occupied emptyAt; split <;> simp
  rw [b,census_add] at a
  omega

def deviation (k t : Nat) := k*(k+1) + t*t - (2*k+1)*t

theorem debit (k t : Nat) : deviation k t + (2*k+1)*t = k*(k+1) + t*t := by
  apply Nat.sub_add_cancel
  rcases (show t ≤ k ∨ k+1 ≤ t by omega) with l|l
  · obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le l
    rw [ha]; grind
  · obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le l
    rw [ha]; grind

noncomputable def costGap (L : List (Box d)) (k : Nat) (c : Window d) :=
  occupied L c * deviation k (crowd L c)

noncomputable def contactSum (L : List (Box d)) :=
  contactsAt L (fun c => occupied L c * crowd L c)

theorem moment (h : Double L) (k : Nat) :
    census 1 1 (costGap L k) + (6*k+3) * census 1 1 (fun c => emptyAt L c * crowd L c) =
    k*(k+1) * filled L + census 1 1 (contactSum L) := by
  have e (c : Window d) : costGap L k c + (2*k+1)*(occupied L c * crowd L c) =
      k*(k+1)*occupied L c + occupied L c * crowd L c * crowd L c := by
    have := congrArg (fun x => occupied L c * x) (debit k (crowd L c))
    unfold costGap
    grind
  have a := congrArg (census 1 1) (funext e)
  rw [census_add,census_mul,flow h,census_add,census_mul,←collect h
    (fun c => occupied L c * crowd L c), ←Nat.mul_assoc] at a
  rw [show (2*k+1)*3 = 6*k+3 by omega] at a
  exact a

end Ternary.Active.Refine
