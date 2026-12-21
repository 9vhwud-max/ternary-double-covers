import Ternary.SpanTightMixed
namespace Ternary.Active.Refine.Foot.Offset.SpanT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

theorem adjusted (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L) = 0) :
    sumI (lines L K) = subtotal K (emptyAt L) ∧
    22*subtotal K (emptyAt L) + 6*subtotal K (single L) ≤ 12*subtotal K (occupied L) +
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
  have test (x) : 7*(K x * occupied L x * crowd L x) + A x + 6*(K x * single L x) ≤
      12*(K x * occupied L x) + K x * crowd L x * crowd L x := by
    by_cases n : K x=0
    · simp [n,A]
    have e := one x
    rw [show K x=1 by have := s.binary x;omega] at e ⊢
    by_cases z : count L x = 0
    · simp [A,emptyAt,z,show K x=1 by have := s.binary x;omega] at e
      simp [A,emptyAt,z,show K x=1 by have := s.binary x;omega,occupied,e,single]
    simp [A,emptyAt,z,occupied,single]
    have := Refine.debit 3 (crowd L x)
    split
    · next t =>
      rcases (show crowd L x=0 ∨ crowd L x=1 by omega) with e|e <;> rw [e] <;> decide
    omega
  have u := census_mono 1 1 test
  rw [census_add,census_add,census_add,census_mul,flow,census_mul,census_mul] at u
  rw [funext mt,←census_sumI 1 1 (fun j x => K x * vote L x j * crowd L x)]
  simp only [Nat.mul_right_comm (K _) (vote L _ _),sumI_mul]
  change 22*census 1 1 A + 6*subtotal K (single L) ≤ 12*subtotal K (occupied L) +
    census 1 1 (fun x => K x * crowd L x * crowd L x)
  unfold subtotal; omega


/-- Directional rounding with an additional credit for degree one. -/
theorem rounded (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L)=0)
    (tight : 12*subtotal K (occupied L) ≤
        10*subtotal K (emptyAt L)+6*subtotal K (single L)+4) :
    subtotal K (emptyAt L) ≤ 5*((2*subtotal K (emptyAt L)+4)/10) := by
  let Z := subtotal K (emptyAt L)
  obtain ⟨cnt,v⟩ := adjusted h w s m
  have lim : 12*Z ≤ sumI (fun j => sumI (meet L K j)) + 4 := by unfold Z;omega
  let D (j) := 12*lines L K j - sumI (meet L K j)
  have row (j) : D j + sumI (meet L K j) = 12*lines L K j := by
    apply Nat.sub_add_cancel
    have t := sumI_mono (RingTight.cap s m j)
    rw [sumI_add,sumI_mul,sumI_mul,sumI_delta] at t
    have := Nat.mul_le_mul_left (2*lines L K j) (w i)
    omega
  have q := congrArg sumI (funext row)
  rw [sumI_add,sumI_mul,cnt] at q
  have short : sumI D ≤ 4 := by unfold Z at lim;omega
  have each (j) : lines L K j ≤ ((2*Z+4)/10)*component L i j := by
    by_cases e : component L i j=0
    · have z (x) : holeAt L K j x=0 := by
        apply Classical.byContradiction;intro a
        obtain ⟨n,_,g⟩ := in_hole a
        have r := (fixed_outside s.direction (s.connected _ n)).2 j g
        have : component L i j=1 := ite_eq_left (same_component r.symm)
        omega
      simp [lines,funext z,census_const]
    have c : component L i j=1 := by unfold component at e ⊢;split <;> grind
    have y (k) : meet L K j k ≤ 2*lines L K k + 2*lines L K j * (if k=j then 1 else 0) := by
      by_cases b : k=j
      · subst k;simpa [c] using RingTight.cap s m j j
      have t := RingTight.cap s m k j
      rw [c,ite_eq_right (Ne.symm b),Nat.mul_one,Nat.mul_zero,Nat.add_zero,
        ←show meet L K j k=meet L K k j from opposite h s _ _] at t
      omega
    have y0 := sumI_mono y
    rw [sumI_add,sumI_mul,cnt,sumI_mul,sumI_delta] at y0
    rw [c,Nat.mul_one]
    have := sumI_ge D j
    have := row j
    unfold Z;omega
  have e := sumI_mono each
  rw [sumI_mul,cnt] at e
  exact Nat.le_trans e (by rw [Nat.mul_comm 5];exact Nat.mul_le_mul_left _ (w i))

end Ternary.Active.Refine.Foot.Offset.SpanT
