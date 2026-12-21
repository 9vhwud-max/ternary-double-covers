import Ternary.GrowRows
/-! Estimate the area of positive windows before the integer step. -/
namespace Ternary.Active.Refine.Foot.Offset.Grow
open Chart Lower Corner Cascade Toll Toll.Contact RG High
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}


private theorem expense (w : Five L) (s : Island L K a i) (x) :
    5*(K x * occupied L x) + 3*hits L K x ≤
    sumI (fun j => score L K i j x) + 3*(K x * occupied L x * crowd L x) + 2*(K x * single L x) := by
  have lim := Grow.weight s x
  by_cases n : K x = 0
  · simp [n] at lim ⊢; omega
  by_cases z : count L x = 0
  · simp [occupied,z] at lim ⊢; omega
  have k : K x = 1 := by have := s.binary x; omega
  simp only [k,occupied,ite_eq_right z,Nat.one_mul] at lim ⊢
  by_cases e : hits L K x=0
  · have act : ∃ j, serves L j x := by
      cases s.connected x n with
      | here => exact ⟨i,s.direction⟩
      | step _ t v => exact ⟨_,keep t v⟩
    obtain ⟨j,g⟩ := act
    have := crowd_size w g
    unfold single; split <;> omega
  obtain ⟨j,m⟩ : ∃ j, used L K j x ≠ 0 := by
    apply Classical.byContradiction; intro h
    have t (j) : used L K j x = 0 := Classical.byContradiction (fun a => h ⟨_,a⟩)
    simp [hits,t,sumI_zero] at e
  have low := least w s m
  by_cases v : 3 ≤ hits L K x
  · have r := (active_rel s m).1
    have p := (cert s m).2.2.1.1.1.2.2.2.1
    have u := competitors _ (cert s m).2.2.1.1.1.1
    rw [p] at u
    have q (l) : component L j l ≤ component L i l := by
      by_cases ck : component L j l=0
      · omega
      rw [show component L i l = 1 from ite_eq_left (same_component (r.symm.trans (rank_eq ck)))]
      unfold component; split <;> decide
    have := sumI_mono q
    simp only [score,v,ite_true]
    change _ ≤ sumI (component L i) + _ + _
    omega
  simp only [score,ite_eq_right v]
  change _ ≤ hits L K x + _ + _
  omega

theorem area (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L) = 0) (b : subtotal K (lateHole L) = 0) :
    5*subtotal K (occupied L) + 8*peaks L K ≤
      810 + 9*subtotal K (emptyAt L) + 2*subtotal K (single L) := by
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

  have e := census_mono 1 1 (expense w s)
  simp only [census_add,census_mul,tally,flow] at e
  have := rows h w s m b
  unfold A at e; unfold subtotal; omega

theorem waste (h : Double L) (w : Five L) (s : Island L K a i) :
    4*subtotal K (emptyAt L) +
        (if subtotal K (spare L) < 20 then 6 else 0) ≤ 4*peaks L K + subtotal K (spare L) := by
  let A (x) := K x * emptyAt L x
  let D (x) := if 10 ≤ spare L x then A x else 0
  have non : (if subtotal K (spare L) < 20 then 6 else 0) ≤ 6*census 1 1 D := by
    split
    · rename_i sm
      apply Nat.le_of_not_lt; intro no
      have c : Clean L K := by
        intro y n z
        apply Nat.lt_of_not_ge; intro e
        have u := point_lower D y
        rw [show D y = K y by simp [D,A,e,emptyAt,z]] at u; omega
      have := clean_twenty h w s c; omega
    omega
  have cap (x) : 4*A x + 6*D x ≤ 4*sumI (fun j => peg L K j x) + K x * spare L x := by
    by_cases n : K x = 0
    · simp [A,D,n]
    by_cases z : count L x = 0
    · obtain ⟨j,g⟩ := live_at h z
      have ax : A x = 1 := by have := s.binary x; simp [A,emptyAt,z]; omega
      unfold D; rw [ax,show K x=1 by have := s.binary x; omega,Nat.one_mul]
      by_cases e : 4 ≤ spare L x
      · split <;> omega
      obtain ⟨p,b⟩ := pure_of_small z g (by omega)
      have a : peg L K j x = 1 := ite_eq_left ⟨n,p,by omega⟩
      have q := sumI_ge (fun u => peg L K u x) j
      rw [a] at q; split <;> omega
    simp [D,A,emptyAt,z]
  have v := census_mono 1 1 cap
  rw [census_add,census_mul,census_mul,census_add,census_mul,census_sumI 1 1 (peg L K)] at v
  unfold peaks
  unfold A at v
  change _ ≤ 4*sumI (fun j => census 1 1 (peg L K j)) + subtotal K (spare L) at v
  change 4*subtotal K (emptyAt L) + _ ≤ _ at v
  omega

end Ternary.Active.Refine.Foot.Offset.Grow
