import Ternary.RingTightRows
/-! A better area inequality from mandatory half scores on missed productive rows. -/
namespace Ternary.Active.Refine.Foot.Offset.RingTight
open Chart Lower Corner Cascade Toll Toll.Contact RG High
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}


private theorem expense (w : Five L) (s : Island L K a i) (x) :
    10*(K x * occupied L x) + 5*hits L K x ≤
    sumI (fun j => score L K i j x) + 5*(K x * occupied L x * crowd L x) + 5*(K x * single L x) := by
  have lim := RingTight.weight s x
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
    have vv (l : Fin d) :
        2*component L i l + used L K l x ≤ score L K i l x + vote L x l := by
      by_cases g : serves L l x
      · simp only [score,ite_eq_right e,ite_eq_left g,vote,component]
        split <;> omega
      have z : used L K l x = 0 := Classical.byContradiction fun c => g (cert s c).2.1
      simp [score,e,g,v,z]
    have b := sumI_mono vv
    rw [sumI_add,sumI_mul,sumI_add] at b
    change 2*sumI (component L i) + hits L K x ≤ _ + crowd L x at b
    omega
  have vv (l : Fin d) :
      vote L x l + used L K l x ≤ score L K i l x := by
    by_cases g : serves L l x
    · simp [score,e,g,vote]
    have z : used L K l x = 0 := Classical.byContradiction fun c => g (cert s c).2.1
    simp [vote,g,z]
  have b := sumI_mono vv
  rw [sumI_add] at b
  change crowd L x + hits L K x ≤ _ at b
  omega

theorem area (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L) = 0) (b : subtotal K (lateHole L) = 0) :
    10*subtotal K (occupied L) + 13*peaks L K ≤
      1620 + 15*subtotal K (emptyAt L) + 5*subtotal K (single L) := by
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

theorem waste (h : Double L) (s : Island L K a i) :
    7*subtotal K (emptyAt L) ≤ 7*peaks L K + subtotal K (spare L) := by
  have q (x) : 7*(K x * emptyAt L x) ≤
      7*sumI (fun j => peg L K j x) + K x * spare L x := by
    by_cases n : K x = 0
    · simp [n]
    by_cases z : count L x = 0
    · obtain ⟨j,g⟩ := live_at h z
      rw [show K x=1 by have := s.binary x;omega,show emptyAt L x=1 from ite_eq_left z]
      by_cases e : 7 ≤ spare L x
      · omega
      obtain ⟨p,b⟩ := pure_of_small z g (by omega)
      have a : peg L K j x = 1 := ite_eq_left ⟨n,p,by omega⟩
      have q := sumI_ge (fun u => peg L K u x) j
      rw [a] at q;omega
    simp [emptyAt,z]
  have v := census_mono 1 1 q
  rw [census_add,census_mul,census_mul,census_sumI 1 1 (peg L K)] at v
  exact v

end Ternary.Active.Refine.Foot.Offset.RingTight
