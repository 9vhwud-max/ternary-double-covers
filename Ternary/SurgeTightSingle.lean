import Ternary.SurgeTightMargin
namespace Ternary.Active.Refine.Foot.Offset.SurgeT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT FoldT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

private theorem solo (w : Five L) (s : Island L K a i) (m : subtotal K (multiple L)=0)
    (n : K x≠0) (z : count L x=0) (g : serves L j x) :
    crowd L x = 1 := by
  have := (crowd_size w g).1
  have t := point_lower (fun y => K y * multiple L y) x
  change _ ≤ subtotal K (multiple L) at t
  rw [m,show K x=1 by have := s.binary x;omega,Nat.one_mul] at t
  simp [multiple,z] at t;omega

private theorem low (w : Five L) (s : Island L K a i) (m : subtotal K (multiple L)=0)
    (n : K x ≠ 0) (z : count L x=0) (g : serves L j x) :
    12*lines L K j + subtotal K (hot L) ≤ sumI (meet L K j)+1 →
    11+subtotal K (hot L) ≤ allAt j (crowd L) x := by
  intro bound
  let D y := 12*holeAt L K j y - holeAt L K j y * allAt j (crowd L) y
  have a (y) : D y + holeAt L K j y * allAt j (crowd L) y = 12*holeAt L K j y := by
    apply Nat.sub_add_cancel
    by_cases b : holeAt L K j y=0
    · simp [b]
    obtain ⟨k,q,p⟩ := in_hole b
    have t := Refine.pressure y p q
    have := solo w s m k q p
    have := competitors y p
    have := w j
    rw [Nat.mul_comm 12]
    exact Nat.mul_le_mul_left _ (by omega)
  have r := congrArg (census 1 1) (funext a)
  rw [census_add,census_mul] at r
  have agg : sumI (meet L K j) =
      census 1 1 (fun y => holeAt L K j y * allAt j (crowd L) y) := by
    simp only [allAt,crowd,sum4,sum3,←sumI_add]
    rw [show (fun y => holeAt L K j y * sumI (fun k =>
      vote L (put y j none) k + (vote L (put y j (some 0)) k +
      vote L (put y j (some 1)) k + vote L (put y j (some 2)) k))) =
      (fun y => sumI (fun k => holeAt L K j y * Contact.hits L j k y)) by
      funext y;rw [sumI_mul];rfl]
    exact (census_sumI 1 1 (fun k y => holeAt L K j y * Contact.hits L j k y)).symm
  rw [←agg] at r
  have p := point_lower D x
  have y := a x
  rw [show holeAt L K j x=1 by simp [holeAt,vote,g,emptyAt,z,show K x=1 by have := s.binary x;omega],Nat.one_mul] at y
  unfold lines at bound;omega

theorem noSingle (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L)=0) (big : 3 ≤ subtotal K (emptyAt L))
    (tight : 12*subtotal K (occupied L) ≤ 10*subtotal K (emptyAt L)+6*subtotal K (single L)+2) :
    subtotal K (single L) = 0 := by
  have zero (x) : K x * single L x=0 := by
    by_cases n : K x=0
    · simp [n]
    unfold single
    split
    · next p =>
      obtain ⟨j,g⟩ : ∃ j, serves L j x := by
        cases s.connected x n with
        | here => exact ⟨i,s.direction⟩
        | step _ t v => exact ⟨_,keep t v⟩
      obtain ⟨v,z⟩ := g.2
      have ny : K (put x j v)≠0 := by rw [s.closed _ _ g];exact n
      have sy := solo w s m ny z (keep g v)
      have t := low w s m ny z (keep g v) (margin h w s m big tight j)
      have ne : v ≠ axis x j := by
        intro t;rw [t,put_back] at z;omega
      have b (u : Cut) : crowd L (put x j u) + (if u=v then 3 else 0) +
          (if u=axis x j then 3 else 0) ≤ 4+hot L (put x j u) := by
        by_cases e : u=v
        · subst u;rw [ite_eq_left rfl,ite_eq_right ne];omega
        rw [ite_eq_right e]
        by_cases a : u=axis x j
        · subst u;rw [put_back,ite_eq_left rfl];omega
        rw [ite_eq_right a]
        have := (crowd_size w (keep g u)).2
        unfold hot;split <;> omega
      have pay (u : Cut) : sum4 (fun k => if k=u then 3 else 0) = 3 := by
        cases u with
        | none => decide
        | some u => revert u;decide +kernel
      have ub : allAt j (crowd L) x ≤ 10+allAt j (hot L) x := by
        have := b none; have := b (some 0);have := b (some 1);have := b (some 2)
        have := pay v;have := pay (axis x j)
        simp only [allAt,sum4,sum3] at *;omega
      have p0 := point_lower (fun y => if axis y j=none then allAt j (fun t => K t * hot L t) y else 0) (put x j none)
      rw [pin,axis_put_self,ite_eq_left rfl] at p0
      change _ ≤ subtotal K (hot L) at p0
      simp only [allAt,sum4,sum3,put_twice,s.closed x j g,show K x=1 by have := s.binary x;omega,Nat.one_mul] at p0 ub t
      omega
    omega
  rw [subtotal,funext zero,census_const,Nat.zero_mul]

end Ternary.Active.Refine.Foot.Offset.SurgeT
