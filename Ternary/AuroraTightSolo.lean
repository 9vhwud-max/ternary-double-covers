import Ternary.AuroraTightMixed
namespace Ternary.Active.Refine.Foot.Offset.AuroraT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT FoldT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

private theorem other (x : Window d) (j : Fin d) (c : 2 ≤ crowd L x) :
    ∃ k, k ≠ j ∧ serves L k x := by
  apply Classical.byContradiction;intro no
  have e (k) : vote L x k ≤ if k=j then 1 else 0 := by
    by_cases t : k=j
    · rw [ite_eq_left t];unfold vote;split <;> decide
    simp [vote,t,show ¬serves L k x from fun g => no ⟨_,t,g⟩]
  have a := sumI_mono e
  rw [sumI_delta] at a; unfold crowd at c;omega

private theorem mark2 (z : count L x=0) (g : serves L j x) (p : serves L k x)
    (ne : k≠j) : multiple L x = 1 := by
  have b (l) : (if l=j then 1 else 0) + (if l=k then 1 else 0) ≤ vote L x l := by
    by_cases e : l=j
    · subst l;simp [vote,g,Ne.symm ne]
    by_cases r : l=k
    · subst l;simp [vote,p,ne]
    simp [e,r]
  have a := sumI_mono b
  rw [sumI_add,sumI_delta,sumI_delta] at a
  exact ite_eq_left ⟨z,a⟩

private theorem plane (s : Island L K a i) (one : subtotal K (multiple L)=1)
    (n : K x ≠ 0) (z : count L x=0)
    (g : serves L j x) (p : serves L k x) (ne : k≠j)
    (t : 2 ≤ Contact.hits L j k x) : Contact.hits L k j x ≤ 2 := by
  let c u := vote L (put x j u) k
  obtain ⟨b,d,u,r,l,e⟩ := arrange c (axis x j)
  have nd := Refine.unique e
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have bad : u≠axis x j := Ne.symm nd.1.2.2
  change 2 ≤ sum4 c at t
  rw [←e,show c (axis x j)=1 by simp [c,put_back,vote,p]] at t
  have v : serves L k (put x j u) := by
    apply Classical.byContradiction;intro no
    have : c u=0 := ite_eq_right no;omega
  obtain ⟨a,q⟩ := v.2
  have nv : K (put (put x j u) k a) ≠ 0 := by
    rw [s.closed _ _ v,s.closed _ _ g];exact n
  have r : put (put x j u) k a ≠ x := by
    intro b
    have y := congrArg (fun w => axis w j) b
    rw [axis_put_other _ _ _ _ ne,axis_put_self] at y;contradiction
  have no : ¬serves L j (put (put x j u) k a) := by
    intro h
    have t := HubTight.pair s nv n r (multiple L)
    rw [mark2 q h (keep v a) ne,mark2 z g p ne,one] at t;omega
  have b := voice _ (keep v a) q j
  rw [show vote L (put (put x j u) k a) j=0 from ite_eq_right no] at b
  have : rival L k (put (put x j u) k a) j ≤ 1 := by unfold rival;split <;> decide
  have hh : Contact.hits L k j (put (put x j u) k a) ≤ 2 := by
    change Contact.hits L k j (put (put x j u) k a) ≤ _ at b
    omega
  have eq (w) : vote L (put (put x j u) k w) j = vote L (put x k w) j := by
    rw [put_comm _ _ _ _ _ (Ne.symm ne)]
    by_cases h : serves L j (put x k w)
    · simp [vote,h,keep h]
    have off : ¬serves L j (put (put x k w) j u) := fun h' => h (by
      simpa only [put_twice,put_back] using keep h' (axis (put x k w) j))
    simp [vote,h,off]
  simpa only [Contact.hits,allAt,put_twice,eq] using hh

private theorem shortfall (s : Island L K a i) (n : K x≠0) (z : count L x=0)
    (g : serves L j x) (v : serves L k x) :
    4 + meet L K j k ≤ Contact.hits L j k x + (2*lines L K j * component L i k + 2*joint L K j k) := by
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
  let f y := 2*component L i k * holeAt L K j y +
      2*(holeAt L K j y*vote L y k) - holeAt L K j y * Contact.hits L j k y
  have e (y) := Nat.sub_add_cancel (p y)
  have t := congrArg (census 1 1) (funext e)
  rw [census_add,census_add,census_mul,census_mul,Nat.mul_right_comm 2 (component L i k)] at t
  have u := point_lower f x
  have c : component L i k=1 := ite_eq_left (same_component
    ((fixed_outside s.direction (s.connected x n)).2 k v).symm)
  have b : holeAt L K j x=1 := by
    simp [holeAt,show K x=1 by have := s.binary x;omega,emptyAt,z,vote,g]
  change census 1 1 f + meet L K j k = 2*lines L K j * component L i k + 2*joint L K j k at t
  rw [show f x=4-Contact.hits L j k x by simp [f,c,b,vote,v]] at u
  omega

/-- A lone multiple hole costs at least six units of margin. -/
theorem six (h : Double L) (w : Five L) (s : Island L K a i)
    (one : subtotal K (multiple L)=1) :
    10*subtotal K (emptyAt L)+6*subtotal K (single L)+12 ≤ 12*subtotal K (occupied L) := by
  obtain ⟨x,n,z,c⟩ : ∃ x, K x ≠ 0 ∧ count L x=0 ∧ 2≤crowd L x := by
    apply Classical.byContradiction;intro no
    have v (x) : K x * multiple L x = 0 := by
      by_cases n : K x=0
      · simp [n]
      simp [multiple,show ¬(count L x=0 ∧ 2 ≤ crowd L x) from fun p => no ⟨_,n,p⟩]
    rw [subtotal,funext v,census_const,Nat.zero_mul] at one;contradiction
  obtain ⟨j,g⟩ := live_at h z
  obtain ⟨k,ne,p⟩ := other x j c
  have u := plane s one n z g p ne
  have v := plane s one n z p g (Ne.symm ne)
  have l : Contact.hits L j k x ≤ 4 := by
    simp only [Contact.hits,allAt,sum4,sum3,vote]; (repeat' split) <;> omega
  have r : Contact.hits L k j x ≤ 4 := by
    simp only [Contact.hits,allAt,sum4,sum3,vote]; (repeat' split) <;> omega
  have small : Contact.hits L j k x + Contact.hits L k j x ≤ 5 := by omega
  let D (j k) := 2*lines L K j * component L i k + 2*joint L K j k - meet L K j k
  let R j := sumI (D j)
  have refund (j k) : D j k + meet L K j k =
      2*lines L K j * component L i k + 2*joint L K j k := Nat.sub_add_cancel (cap s j k)
  have ex : 3 ≤ D j k + D k j := by
    have := shortfall s n z g p
    have := shortfall s n z p g
    have := refund j k;have := refund k j;omega
  have hi : 3 ≤ sumI R := by
    have b (l) : R j*(if l=j then 1 else 0) + R k*(if l=k then 1 else 0) ≤ R l := by
      by_cases e : l=j
      · subst l; simp [Ne.symm ne]
      by_cases f : l=k
      · subst l; simp [ne]
      simp [e,f]
    have y := sumI_mono b
    rw [sumI_add,sumI_mul,sumI_mul,sumI_delta,sumI_delta] at y
    have : D j k ≤ R j := sumI_ge _ _
    have : D k j ≤ R k := sumI_ge _ _
    omega
  have row (j) : R j + sumI (meet L K j) =
      2*sumI (component L i) *lines L K j + 2*sumI (joint L K j) := by
    have t := congrArg sumI (funext (refund j))
    rw [sumI_add,sumI_add,sumI_mul,sumI_mul,Nat.mul_right_comm] at t;exact t
  have q := congrArg sumI (funext row)
  rw [sumI_add,sumI_add,sumI_mul,sumI_mul] at q
  have b := Nat.mul_le_mul_right (sumI (lines L K)) (Nat.mul_le_mul_left 2 (w i))
  obtain ⟨cnt,m⟩ := mixed h w s
  omega

end Ternary.Active.Refine.Foot.Offset.AuroraT
