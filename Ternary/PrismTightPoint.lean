import Ternary.VaultTightFinal
namespace Ternary.Active.Refine.Foot.Offset.PrismT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT FoldT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

private theorem equalRow {f g : Fin d → Nat} (p : ∀ k, f k ≤ g k)
    (eq : sumI g ≤ sumI f) (k) : f k = g k := by
  have t := p k
  apply Nat.le_antisymm t;apply Nat.le_of_not_lt;intro bad
  have y (j) : f j + (if j=k then 1 else 0) ≤ g j := by
    by_cases e : j=k
    · subst j;rw [ite_eq_left rfl];omega
    simpa [e] using p j
  have v := sumI_mono y
  rw [sumI_add,sumI_delta] at v;omega

private theorem equalPoint {f g : Window d → Nat} (p : ∀ x, f x ≤ g x)
    (eq : census 1 1 g ≤ census 1 1 f) (x) : f x = g x := by
  let u y := g y - f y
  have y (z) : u z + f z = g z := Nat.sub_add_cancel (p z)
  have t := congrArg (census 1 1) (funext y)
  rw [census_add] at t
  have := point_lower u x;have := y x;omega

private theorem line (w : Five L) (s : Island L K a i) (z : count L x = 0) :
    contactsAt L (fun y => K y * crowd L y) x ≤ K x * (10 + 2*crowd L x) * crowd L x ∧
    contactsAt L K x = 4*K x*crowd L x ∧
    (K x=1 → contactsAt L (fun y => K y * crowd L y) x = (10 + 2*crowd L x) * crowd L x →
      ∀ j, serves L j x → allAt j (crowd L) x = 10 + 2*crowd L x) := by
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
  refine ⟨y,rfl,?_⟩
  intro one eq j g
  have t := equalRow cap (by rw [sumI_mul,one,Nat.one_mul]; exact Nat.le_of_eq eq.symm) j
  simp only [allAt,sum4,sum3,s.closed x j g,one,Nat.one_mul,vote,ite_eq_left g,Nat.mul_one] at t
  exact t

structure Tight (L : List (Box d)) (K : Window d → Nat)
    (a : Window d) (i : Fin d) : Prop where
  h : Double L
  w : Five L
  s : Island L K a i
  eq : 10*subtotal K (emptyAt L) + 8*subtotal K (multiple L) =
      12*subtotal K (occupied L)

namespace Tight
variable (f : Tight L K a i)
include f

theorem exact (x) (n : K x ≠ 0) :
    (count L x ≠ 0 → 3 ≤ crowd L x) ∧
    (count L x = 0 → ∀ j, serves L j x → allAt j (crowd L) x = 10 + 2*crowd L x) := by
  have h := f.h
  have s := f.s
  have w := f.w
  let b x := K x * crowd L x
  have test (x) :
      10*(K x * emptyAt L x) + 8*(K x * multiple L x) +
        contactsAt L b x + 7*(K x * crowd L x) ≤
      12*(K x * occupied L x) + b x * crowd L x + 7*contactsAt L K x := by
    by_cases z : count L x=0
    · obtain ⟨j,g⟩ := live_at h z
      obtain ⟨r,t,_⟩ := line w s z
      obtain ⟨p,q⟩ := crowd_size w g
      unfold b;rw [t]
      have bin := s.binary x
      rcases (by omega : crowd L x=1 ∨ crowd L x=2 ∨ crowd L x=3 ∨ crowd L x=4 ∨ crowd L x=5)
        with e|e|e|e|e <;> simp [z,occupied,emptyAt,multiple,e] at r ⊢ <;> omega
    simp [z,occupied,emptyAt,multiple,contactsAt,b]
    have := Refine.debit 3 (crowd L x)
    have := s.binary x
    by_cases k : K x=0
    · simp [k]
    simp only [show K x=1 by omega,Nat.one_mul]
    omega
  have t := equalPoint test (by
    simp only [census_add,census_mul,collect h]
    have := f.eq
    unfold b subtotal at *
    omega) x
  have one : K x=1 := by have := s.binary x;omega
  constructor
  · intro z
    simp [occupied,emptyAt,multiple,contactsAt,z,b,one] at t
    rcases (by omega : crowd L x=0 ∨ crowd L x=1 ∨ crowd L x=2 ∨ 3≤crowd L x)
      with e|e|e|e <;> simp [e] at t ⊢
  intro z
  obtain ⟨j,g⟩ := live_at h z
  obtain ⟨r,ck,u⟩ := line w s z
  apply u one
  obtain ⟨p,q⟩ := crowd_size w g
  unfold b at t
  rw [ck] at t
  rcases (by omega : crowd L x=1 ∨ crowd L x=2 ∨ crowd L x=3 ∨ crowd L x=4 ∨ crowd L x=5)
    with e|e|e|e|e <;> simp [z,occupied,emptyAt,multiple,e,one] at r t ⊢ <;> omega

theorem hit (n : K x ≠ 0) (z : count L x=0) (g : serves L j x) (k) :
    Contact.hits L j k x = 2*component L j k + 2*vote L x k := by
  have bound (k) : Contact.hits L j k x ≤ 2*component L j k + 2*vote L x k := by
    by_cases ck : component L j k=0
    · have off (u) : ¬serves L k (put x j u) := fun v => by
        have : component L j k = 1 := ite_eq_left (linked (keep g u) v)
        omega
      simp [Contact.hits,allAt,sum4,sum3,vote,off]
    by_cases p : serves L k x
    · simp [Contact.hits,allAt,sum4,sum3,vote,p]; (repeat' split) <;> omega
    have u := voice _ g z k
    rw [show vote L x k=0 from ite_eq_right p] at u
    change Contact.hits L j k x ≤ _ at u
    have : rival L j x k ≤ 1 := by unfold rival;split <;> decide
    omega
  apply equalRow bound
  rw [sumI_add,sumI_mul,sumI_mul]
  have r : sumI (fun k => Contact.hits L j k x) = allAt j (crowd L) x := by
    simp only [Contact.hits,allAt,crowd,sum4,sum3,sumI_add]
  rw [r,(f.exact x n).2 z j g]
  have := f.w j
  unfold crowd;omega

end Tight
end Ternary.Active.Refine.Foot.Offset.PrismT
