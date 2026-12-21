import Ternary.RingTightRate
/-! Contact deficits force all five axis counts to agree. -/
namespace Ternary.Active.Refine.Foot.Offset.RingTight
open Chart Lower Corner Cascade Toll Toll.Contact RG
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}

noncomputable def lines (L : List (Box d)) (K : Window d → Nat) (j : Fin d) :=
  census 1 1 (holeAt L K j)

noncomputable def meet (L : List (Box d)) (K : Window d → Nat) (j k : Fin d) :=
  subtotal (holeAt L K j) (Contact.hits L j k)

theorem cap (s : Island L K a i) (m : subtotal K (multiple L) = 0) (j k) :
    meet L K j k ≤ 2*lines L K j * component L i k +
      2*lines L K j * (if k=j then 1 else 0) := by
  have p (x) : holeAt L K j x * Contact.hits L j k x ≤
      2*component L i k * holeAt L K j x +
      2*(if k=j then 1 else 0)*holeAt L K j x := by
    by_cases n : K x=0
    · simp [holeAt,n]
    by_cases z : count L x=0
    · by_cases g : serves L j x
      · have lim : Contact.hits L j k x ≤ 2*component L i k + 2*(if k=j then 1 else 0) := by
          by_cases c : component L i k=0
          · have off (u) : ¬serves L k (put x j u) := by
              intro v
              have t : K (put x j u) ≠ 0 := by rw [s.closed x j g]; exact n
              have r := (fixed_outside s.direction (s.connected _ t)).2 k v
              have : component L i k = 1 := ite_eq_left (same_component r.symm)
              omega
            simp [Contact.hits,allAt,sum4,sum3,vote,off]
          by_cases e : k=j
          · subst k; simp [Contact.hits,allAt,sum4,sum3,vote,keep g];omega
          have u := voice _ g z k
          rw [show vote L x k=0 from ite_eq_right (fun p => e (High.only s m n z p g))] at u
          change Contact.hits L j k x ≤ _ at u
          have : rival L j x k ≤ 1 := by unfold rival; split <;> decide
          omega
        rw [Nat.mul_comm,←Nat.add_mul]
        exact Nat.mul_le_mul_right _ lim
      simp [holeAt,g,vote]
    simp [holeAt,z,emptyAt]
  have t := census_mono 1 1 p
  rw [census_add,census_mul,census_mul,Nat.mul_right_comm 2,Nat.mul_right_comm 2 (if k=j then 1 else 0)] at t
  exact t

theorem mass (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L) = 0) :
    sumI (lines L K) = subtotal K (emptyAt L) ∧
    22*subtotal K (emptyAt L) ≤ 12*subtotal K (occupied L) +
      sumI (fun j => sumI (meet L K j)) := by
  let A (x) := K x * emptyAt L x
  have one (x) : K x * emptyAt L x * crowd L x = A x := by
    by_cases n : K x = 0
    · simp [n,A]
    by_cases z : count L x=0
    · obtain ⟨j,g⟩ := live_at h z
      have t := (crowd_size w g).1
      have p := point_lower (fun x => K x * multiple L x) x
      change _ ≤ subtotal K (multiple L) at p
      rw [m,show K x = 1 by have := s.binary x; omega,Nat.one_mul] at p
      simp [multiple,z] at p
      rw [show crowd L x = 1 by omega,Nat.mul_one]
    simp [A,emptyAt,z]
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
  rw [funext one] at flow

  constructor
  · unfold lines
    rw [←census_sumI 1 1 (holeAt L K)]
    simp only [holeAt,sumI_mul]
    change census 1 1 (fun x => K x * emptyAt L x * crowd L x) = _
    rw [funext one];rfl
  have mt (j) : sumI (meet L K j) =
      census 1 1 (fun x => K x * vote L x j * crowd L x) := by
    change sumI (fun k => meet L K j k) = _
    simp only [meet,returns h s,crowd,←sumI_mul]
    exact (census_sumI 1 1 (fun k x => K x * vote L x j * vote L x k)).symm
  have test (x) : 7*(K x * occupied L x * crowd L x) + A x ≤
      12*(K x * occupied L x) + K x * crowd L x * crowd L x := by
    by_cases n : K x=0
    · simp [n,A]
    have e := one x
    rw [show K x=1 by have := s.binary x;omega] at e ⊢
    by_cases z : count L x = 0
    · simp [A,emptyAt,z,show K x=1 by have := s.binary x;omega] at e
      simp [A,emptyAt,z,show K x=1 by have := s.binary x;omega,occupied,e]
    simp [A,emptyAt,z,occupied];have := Refine.debit 3 (crowd L x);omega
  have u := census_mono 1 1 test
  rw [census_add,census_add,census_mul,flow,census_mul] at u
  rw [funext mt,←census_sumI 1 1 (fun j x => K x * vote L x j * crowd L x)]
  simp only [Nat.mul_right_comm (K _) (vote L _ _),sumI_mul]
  change 22*census 1 1 A ≤ 12*subtotal K (occupied L) +
    census 1 1 (fun x => K x * crowd L x * crowd L x)
  unfold subtotal; omega

end Ternary.Active.Refine.Foot.Offset.RingTight
