import Ternary.SurgeTightPeak
namespace Ternary.Active.Refine.Foot.Offset.AuroraT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT FoldT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

noncomputable def joint (L : List (Box d)) (K : Window d → Nat) (j k : Fin d) :=
  census 1 1 (fun x => holeAt L K j x * vote L x k)

theorem flip (j k) : joint L K j k = joint L K k j := by
  simp only [joint,holeAt,Nat.mul_right_comm (K _ * emptyAt L _) (vote L _ j)]

theorem cap (s : Island L K a i) (j k) :
    meet L K j k ≤ 2*lines L K j * component L i k +
      2*joint L K j k := by
  have p (x) : holeAt L K j x * Contact.hits L j k x ≤
      2*component L i k * holeAt L K j x +
      2*(holeAt L K j x*vote L x k) := by
    by_cases n : K x=0
    · simp [holeAt,n]
    by_cases z : count L x=0
    · by_cases g : serves L j x
      · have lim : Contact.hits L j k x ≤ 2*component L i k + 2*vote L x k := by
          by_cases c : component L i k=0
          · have off (u) : ¬serves L k (put x j u) := by
              intro v
              have t : K (put x j u) ≠ 0 := by rw [s.closed x j g]; exact n
              have r := (fixed_outside s.direction (s.connected _ t)).2 k v
              have : component L i k = 1 := ite_eq_left (same_component r.symm)
              omega
            simp [Contact.hits,allAt,sum4,sum3,vote,off]
          by_cases e : serves L k x
          · simp [Contact.hits,allAt,sum4,sum3,vote,e]; (repeat' split) <;> omega
          have u := voice _ g z k
          rw [show vote L x k=0 from ite_eq_right e] at u
          change Contact.hits L j k x ≤ _ at u
          have : rival L j x k ≤ 1 := by unfold rival; split <;> decide
          omega
        rw [←Nat.mul_assoc 2 (holeAt L K j x),Nat.mul_right_comm 2 (holeAt L K j x),Nat.mul_comm (holeAt L K j x),←Nat.add_mul]
        exact Nat.mul_le_mul_right _ lim
      simp [holeAt,g,vote]
    simp [holeAt,z,emptyAt]
  have t := census_mono 1 1 p
  rw [census_add,census_mul,census_mul,Nat.mul_right_comm 2 (component L i k)] at t
  exact t

theorem mixed (h : Double L) (w : Five L) (s : Island L K a i) :
    subtotal K (emptyAt L) + subtotal K (multiple L) ≤ sumI (lines L K) ∧
    2*sumI (fun j => sumI (joint L K j)) + 6*subtotal K (emptyAt L) +
      4*subtotal K (multiple L) + 14*sumI (lines L K) + 6*subtotal K (single L) ≤
      12*subtotal K (occupied L) + sumI (fun j => sumI (meet L K j)) := by
  let F x := K x * emptyAt L x * crowd L x
  have cnt : sumI (lines L K) = census 1 1 F := by
    unfold lines
    rw [←census_sumI 1 1 (holeAt L K)]
    simp only [holeAt,sumI_mul];rfl
  have jt : sumI (fun j => sumI (joint L K j)) = census 1 1 (fun x => F x * crowd L x) := by
    have row (j) : sumI (joint L K j) = census 1 1 (fun x => holeAt L K j x * crowd L x) := by
      change sumI (fun k => joint L K j k) = _
      unfold joint
      rw [←census_sumI 1 1 (fun k x => holeAt L K j x * vote L x k)]
      simp only [sumI_mul];rfl
    rw [funext row,←census_sumI 1 1 (fun j x => holeAt L K j x * crowd L x)]
    simp only [holeAt,Nat.mul_right_comm (K _ * emptyAt L _) (vote L _ _),sumI_mul];rfl
  rw [cnt,jt]
  constructor
  · unfold subtotal;rw [←census_add];apply census_mono;intro x
    by_cases z : count L x=0
    · obtain ⟨j,g⟩ := live_at h z
      have := crowd_size w g; have := s.binary x
      by_cases p : K x=0
      · simp [p,F]
      simp [F,emptyAt,z,multiple,show K x=1 by omega];split <;> omega
    simp [F,emptyAt,multiple,z]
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
  have mt (j) : sumI (meet L K j) =
      census 1 1 (fun x => K x * vote L x j * crowd L x) := by
    change sumI (fun k => meet L K j k) = _
    simp only [meet,returns h s,crowd,←sumI_mul]
    exact (census_sumI 1 1 (fun k x => K x * vote L x j * vote L x k)).symm
  have test (x) : 2*(F x * crowd L x) + 6*(K x * emptyAt L x) + 4*(K x * multiple L x) +
      7*(K x * occupied L x * crowd L x) + 6*(K x * single L x) ≤
      12*(K x * occupied L x) + K x * crowd L x * crowd L x + 7*F x := by
    by_cases n : K x=0
    · simp [n,F]
    have one : K x=1 := by have := s.binary x;omega
    by_cases z : count L x=0
    · obtain ⟨j,g⟩ := live_at h z
      have := crowd_size w g
      rcases (by omega : crowd L x=1 ∨ crowd L x=2 ∨ crowd L x=3 ∨ crowd L x=4 ∨ crowd L x=5)
        with e|e|e|e|e <;> simp [F,one,z,e,occupied,multiple,emptyAt,single]
    simp [F,one,z,occupied,single,multiple,emptyAt]
    have := Refine.debit 3 (crowd L x)
    split
    · rcases (show crowd L x=0 ∨ crowd L x=1 by omega) with e|e <;> rw [e] <;> decide
    omega
  have u := census_mono 1 1 test
  simp only [census_add,census_mul,flow] at u
  rw [funext mt,←census_sumI 1 1 (fun j x => K x * vote L x j * crowd L x)]
  simp only [Nat.mul_right_comm (K _) (vote L _ _),sumI_mul]
  unfold F subtotal crowd at *
  omega

end Ternary.Active.Refine.Foot.Offset.AuroraT
