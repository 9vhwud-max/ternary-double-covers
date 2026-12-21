import Ternary.FoldTightFinal
/-! Island-local version of the integral contact bound, retaining both penalties. -/
namespace Ternary.Active.Refine.Foot.Offset.VaultT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j : Fin d}

private theorem line (w : Five L) (s : Island L K a i) (z : count L x = 0) :
    contactsAt L (fun y => K y * crowd L y) x ≤ K x * (10 + 2*crowd L x) * crowd L x ∧
    contactsAt L K x = 4*K x*crowd L x := by
  have cap (j) :
      allAt j (fun y => K y * crowd L y) x * vote L x j ≤
        K x * (10 + 2*crowd L x) * vote L x j := by
    by_cases g : serves L j x
    · have t := Refine.pressure x g z
      have := joint_count g
      have := w j
      have u : allAt j (crowd L) x ≤ 10+2*crowd L x := by omega
      have r : allAt j (fun y => K y * crowd L y) x = K x * allAt j (crowd L) x := by
        simp only [allAt,sum4,sum3,s.closed x j g,Nat.mul_add]
      rw [r]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ u)
    simp [vote,g]
  have row (j) : allAt j K x * vote L x j = 4*K x * vote L x j := by
    by_cases p : serves L j x
    · simp only [allAt,sum4,sum3,s.closed x j p]
      rw [show K x + (K x + K x + K x) = 4*K x by omega]
    simp [vote,p]
  have y := sumI_mono cap
  rw [sumI_mul] at y
  simp only [contactsAt,emptyAt,z,ite_true,Nat.one_mul,row,sumI_mul]
  exact ⟨y,rfl⟩

theorem mixed (h : Double L) (w : Five L) (s : Island L K a i) :
    10*subtotal K (emptyAt L) + 8*subtotal K (multiple L) + 6*subtotal K (single L) ≤
      12*subtotal K (occupied L) := by
  let b x := K x * crowd L x
  have test (x) :
      10*(K x * emptyAt L x) + 8*(K x * multiple L x) + 6*(K x * single L x) +
        contactsAt L b x + 7*(K x * crowd L x) ≤
      12*(K x * occupied L x) + b x * crowd L x + 7*contactsAt L K x := by
    by_cases z : count L x=0
    · obtain ⟨j,g⟩ := live_at h z
      obtain ⟨r,t⟩ := line w s z
      obtain ⟨p,q⟩ := crowd_size w g
      unfold b;rw [t]
      have bin := s.binary x
      rcases (by omega : crowd L x=1 ∨ crowd L x=2 ∨ crowd L x=3 ∨ crowd L x=4 ∨ crowd L x=5)
        with e|e|e|e|e <;> simp [z,occupied,emptyAt,multiple,single,e] at r ⊢ <;> omega
    simp [z,occupied,emptyAt,multiple,single,contactsAt,b]
    have := Refine.debit 3 (crowd L x)
    have := s.binary x
    by_cases k : K x=0
    · simp [k]
    simp only [show K x=1 by omega,Nat.one_mul]
    split
    · rcases (show crowd L x=0 ∨ crowd L x=1 by omega) with e|e <;> rw [e] <;> decide
    omega
  have u := census_mono 1 1 test
  simp only [census_add,census_mul,collect h] at u
  unfold subtotal;omega

end Ternary.Active.Refine.Foot.Offset.VaultT
