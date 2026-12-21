import Ternary.HighPeak
/-! A single exception forces the same line count in every direction. -/
namespace Ternary.Active.Refine.Foot.Offset.High
open Chart Lower Corner Cascade Toll Toll.Contact RG
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}

private theorem two_points {y : Window d} (ne : x ≠ y) (g : Window d → Nat) :
    g x + g y ≤ census 1 1 g := by
  let P (v) := if v=x then g v else 0
  let Q (v) := if v=x then 0 else g v
  have b (v) : P v + Q v = g v := by unfold P Q; split <;> omega
  have e := congrArg (census 1 1) (funext b)
  rw [census_add] at e
  rw [←e]
  simpa [P,Q,Ne.symm ne] using Nat.add_le_add (point_lower P x) (point_lower Q y)



theorem exception_balance (h : Double L) (w : Five L) (s : Island L K a i)
    (sm : subtotal K (spare L) = 10) (m : subtotal K (multiple L) = 0)
    (ns : subtotal K (single L) = 0) :
    ∃ u, subtotal K (emptyAt L) = 5*u := by
  obtain ⟨x,n,z,b⟩ : ∃ x, K x ≠ 0 ∧ count L x=0 ∧ 10 ≤ spare L x := by
    apply Classical.byContradiction; intro no
    have c : Clean L K := fun y k g => Nat.lt_of_not_ge (fun p => no ⟨_,k,g,p⟩)
    have := clean_twenty h w s c; omega
  have one (y) (n : K y ≠ 0) (z : count L y=0) : crowd L y=1 := by
    obtain ⟨j,g⟩ := live_at h z
    have u := point_lower (fun v => K v * multiple L v) y
    change _ ≤ subtotal K (multiple L) at u
    rw [m,show K y=1 by have := s.binary y; omega,Nat.one_mul] at u
    have := crowd_size w g
    simp [multiple,z] at u; omega
  obtain ⟨j,g⟩ := live_at h z
  have t : Exception L K x j := by
    refine ⟨n,z,g,one x n z,?_⟩
    intro y l k q r ne
    have a := two_points ne (fun v => K v * spare L v)
    rw [show K x=1 by have := s.binary x; omega,
      show K y=1 by have := s.binary y; omega,Nat.one_mul,Nat.one_mul] at a
    unfold subtotal at sm
    obtain ⟨p,o⟩ := pure_of_small q r (by omega)
    exact ⟨p,by omega⟩
  have st := strain h w s t (by
    intro y k
    have u := point_lower (fun v => K v * single L v) y
    change _ ≤ subtotal K (single L) at u
    rw [ns,show K y=1 by have := s.binary y; omega,Nat.one_mul] at u
    omega)
  have r := (fixed_outside s.direction (s.connected x n)).2 j g
  have large : sumI (component L i) = 5 := by
    have := competitors x g
    rw [st.2.2.2.1] at this
    have q (l) : component L j l ≤ component L i l := by
      by_cases ck : component L j l=0
      · omega
      rw [show component L i l = 1 from ite_eq_left (same_component (r.symm.trans (rank_eq ck)))]
      unfold component; split <;> decide
    have := sumI_mono q
    have := w i; omega
  have top : 10 ≤ allAt j (crowd L) x := by
    obtain ⟨a',b',c',ff,r0,r1⟩ := arrange (fun u => crowd L (put x j u)) (axis x j)
    have no := unique r1
    simp only [List.nodup_cons,List.mem_cons,not_or] at no
    have middle0 := middle h w s t (by
      intro y k
      have u := point_lower (fun v => K v * single L v) y
      change _ ≤ subtotal K (single L) at u
      rw [ns,show K y=1 by have := s.binary y; omega,Nat.one_mul] at u; omega)
    have := middle0 a' (Ne.symm no.1.1)
    have := middle0 b' (Ne.symm no.1.2.1)
    have := middle0 c' (Ne.symm no.1.2.2.1)
    rw [allAt,←r1,put_back,t.solo]
    omega
  have id : sumI (fun k => Contact.hits L j k x) = 12 := by
    rw [←(spread h w s t top (by omega)).1]
    simp only [Contact.hits,allAt,sum4,sum3,crowd,sumI_add]
  have full (k) (ne : j ≠ k) (ck : component L i k ≠ 0) : Contact.hits L j k x = 2 := by
    let c := Contact.hits L j k x
    have q (l) : Contact.hits L j l x + c * (if l=j then 1 else 0) =
        c*component L i l + 4*(if l=j then 1 else 0) := by
      by_cases u : l=j
      · subst l
        simp [Contact.hits,allAt,sum4,sum3,vote,keep g,component,same_component r.symm,Nat.add_comm]
      simp only [ite_eq_right u,Nat.mul_zero,Nat.add_zero]
      by_cases cl : component L i l = 0
      · have off (v) : ¬serves L l (put x j v) := by
          intro e
          have eq := Nat.le_antisymm ((keep g v).1.2 l e.1.1) (e.1.2 j (keep g v).1.1)
          have : component L i l = 1 := ite_eq_left (same_component (r.symm.trans eq))
          omega
        simp [cl,Contact.hits,allAt,sum4,sum3,vote,off]
      rw [show component L i l=1 from ite_eq_left (same_component (rank_eq cl)),Nat.mul_one]
      exact Contact.same h w s t (Ne.symm u) ne (r.trans (rank_eq cl)) (r.trans (rank_eq ck))
    have v := congrArg sumI (funext q)
    rw [sumI_add,id,sumI_mul,sumI_delta,sumI_add,sumI_mul,large,sumI_mul,sumI_delta] at v
    change c=2; omega
  have line (k) : census 1 1 (holeAt L K k) = census 1 1 (holeAt L K j)*component L i k := by
    by_cases ck : component L i k=0
    · have off (y) : holeAt L K k y = 0 := by
        by_cases v : K y = 0
        · simp [holeAt,v]
        have ng : ¬serves L k y := by
          intro p
          have eq := (fixed_outside s.direction (s.connected y v)).2 k p
          have : component L i k = 1 := ite_eq_left (same_component eq.symm)
          omega
        simp [holeAt,vote,ng]
      rw [funext off,census_const,ck]; simp
    rw [show component L i k=1 from ite_eq_left (same_component (rank_eq ck)),Nat.mul_one]
    by_cases e : j=k
    · rw [e]
    have v := opposite h s j k
    rw [Contact.frontier w t e (Ne.symm e) (r.trans (rank_eq ck)).symm] at v
    have q (y) : holeAt L K j y * Contact.hits L j k y = 2*holeAt L K j y := by
      by_cases u : K y = 0
      · simp [holeAt,u]
      by_cases a : count L y = 0
      · by_cases f : serves L j y
        · by_cases ne : y=x
          · rw [ne,full k e ck,Nat.mul_comm]
          rw [fill w (t.other y j u a f ne) e (r.trans (rank_eq ck)),Nat.mul_comm]
        simp [holeAt,vote,f]
      simp [holeAt,emptyAt,a]
    rw [subtotal,funext q,census_mul] at v; omega
  have q := congrArg sumI (funext line)
  rw [sumI_mul,large,←census_sumI 1 1 (holeAt L K)] at q
  have u (y) : sumI (fun k => holeAt L K k y) = K y * emptyAt L y := by
    simp only [holeAt,sumI_mul]
    by_cases n : K y = 0
    · simp [n]
    by_cases z : count L y=0
    · rw [show sumI (vote L y) = 1 from one y n z,Nat.mul_one]
    simp [emptyAt,z]
  rw [funext u,Nat.mul_comm] at q
  exact ⟨_,q⟩

end Ternary.Active.Refine.Foot.Offset.High
