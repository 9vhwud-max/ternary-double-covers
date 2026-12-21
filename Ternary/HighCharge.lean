import Ternary.HighRigid
/-! A missing pure line costs ten instead of two even when
the exceptional line belongs to a later-rank hole. -/
namespace Ternary.Active.Refine.Foot.Offset.High
open Chart Lower Corner Cascade Toll Toll.Contact RG SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}

theorem short (h : Double L) (w : Five L) (s : Island L K a i)
    (sm : subtotal K (spare L) < 20) (m : subtotal K (multiple L) = 0) :
    38*subtotal K (emptyAt L) + 440 ≤ 9720 + 55*subtotal K (spare L) := by
  let A (x) := K x * emptyAt L x
  let D (x) := if 10 ≤ spare L x then A x else 0
  have non : 1 ≤ census 1 1 D := by
    apply Nat.le_of_not_lt; intro no
    have c : Clean L K := by
      intro y n z
      apply Nat.lt_of_not_ge; intro e
      have u := point_lower D y
      rw [show D y = K y by simp [D,A,e,emptyAt,z]] at u; omega
    have := clean_twenty h w s c; omega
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
  have cap (x) : 2*A x + 8*D x ≤ 2*sumI (fun j => mark L K j x) + K x * spare L x := by
    by_cases n : K x = 0
    · simp [A,D,n]
    by_cases z : count L x = 0
    · obtain ⟨j,g⟩ := live_at h z
      have ax : A x = 1 := by have := s.binary x; simp [A,emptyAt,z]; omega
      unfold D; rw [ax,show K x=1 by have := s.binary x; omega,Nat.one_mul]
      by_cases e : 2 ≤ spare L x
      · split <;> omega
      obtain ⟨p,b⟩ := pure_of_small z g (by omega)
      have a : mark L K j x = 1 := ite_eq_left ⟨n,p,by omega⟩
      have q := sumI_ge (fun u => mark L K u x) j
      rw [a] at q; split <;> omega
    simp [D,A,emptyAt,z]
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
  have eq := congrArg (census 1 1) (funext (Contact.total s))
  rw [census_add,(Contact.tally (K:=K) w).1,flow] at eq
  have v := census_mono 1 1 cap
  rw [census_add,census_mul,census_mul,census_add,census_mul,census_sumI 1 1 (mark L K)] at v
  have := low w s sm
  unfold T at *
  unfold A at *
  unfold subtotal at *
  omega

end Ternary.Active.Refine.Foot.Offset.High
