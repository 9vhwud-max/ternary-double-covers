import Ternary.SurgeTightParity
namespace Ternary.Active.Refine.Foot.Offset.SurgeT.Pair
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT FoldT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

private theorem double (F : Window d → Nat) (bit : ∀ x, F x ≤ 1)
    (big : 2 ≤ census 1 1 F) : ∃ x y, x≠y ∧ F x=1 ∧ F y=1 := by
  obtain ⟨x,u⟩ : ∃ x, F x=1 := by
    apply Classical.byContradiction;intro no
    have z (x) : F x=0 := by have := bit x;have : F x ≠ 1 := fun h => no ⟨x,h⟩;omega
    rw [funext z,census_const,Nat.zero_mul] at big;omega
  apply Classical.byContradiction;intro no
  have y (t) : F t ≤ if t=x then 1 else 0 := by
    have := bit t
    by_cases e : t=x
    · rw [ite_eq_left e];omega
    have : F t ≠ 1 := fun v => no ⟨x,t,Ne.symm e,u,v⟩
    omega
  have c := census_mono 1 1 y
  rw [chart_point] at c;omega

private theorem pay (u : Cut) : sum4 (fun k => if k=u then 3 else 0) = 3 := by
  cases u with
  | none => decide
  | some u => revert u;decide +kernel

private theorem apart (f : Hard L K a i) (X : One L K x j) (Y : One L K y j)
    (ne : x≠y) : False := by
  obtain ⟨v,z⟩ := X.g.2
  have p := X.p
  have q := Y.p
  have nv : v≠axis x j := by intro t;rw [t,put_back] at z;omega
  have lim := (data f X).2.1
  have h := f.s.closed x j X.g
  have t (b) : crowd L (put x j b) ≤ 5 := (crowd_size f.w (keep X.g b)).2
  by_cases eq : put y j none = put x j none
  · have y0 : put x j (axis y j) = y := by
      simpa only [put_twice,put_back] using congrArg (fun t => put t j (axis y j)) eq.symm
    have yn : v ≠ axis y j := by intro e;rw [e,y0] at z;omega
    have diff : axis x j ≠ axis y j := by intro e;rw [←e,put_back] at y0;contradiction
    have sy := ((crowd_size f.w (keep X.g v)).1)
    have a := point_lower (fun t => K t * multiple L t) (put x j v)
    change _ ≤ subtotal K (multiple L) at a
    rw [f.m,h] at a
    have nx := X.n
    have lo : crowd L (put x j v) ≤ 1 := by
      apply Nat.le_of_not_lt;intro b
      simp [multiple,z,show 2≤crowd L (put x j v) by omega,nx] at a
    have ub (u) : crowd L (put x j u) + (if u=v then 4 else 0) +
        (if u=axis x j then 4 else 0) + (if u=axis y j then 4 else 0) ≤ 5 := by
      by_cases e : u=v
      · subst u;rw [ite_eq_left rfl,ite_eq_right nv,ite_eq_right yn];omega
      rw [ite_eq_right e]
      by_cases b : u=axis x j
      · subst u;rw [put_back,ite_eq_left rfl,ite_eq_right diff];omega
      rw [ite_eq_right b]
      by_cases c : u=axis y j
      · subst u;rw [y0,ite_eq_left rfl];omega
      rw [ite_eq_right c];have := t u;omega
    have := ub none;have := ub (some 0);have := ub (some 1);have := ub (some 2)
    have pay4 (u : Cut) : sum4 (fun k => if k=u then 4 else 0)=4 := by
      cases u with
      | none => decide
      | some u => revert u;decide
    have := pay4 v;have := pay4 (axis x j);have := pay4 (axis y j)
    simp only [allAt,sum4,sum3] at *
    omega
  have mx := (data f Y).2.2.2 _ X.n (Ne.symm eq) X.g
  have sy := point_lower (fun t => K t * multiple L t) (put x j v)
  change _ ≤ subtotal K (multiple L) at sy
  rw [f.m,h] at sy
  have nx := X.n
  have lo : crowd L (put x j v) ≤ 1 := by
    apply Nat.le_of_not_lt;intro b
    simp [multiple,z,show 2≤crowd L (put x j v) by omega,nx] at sy
  have ub (u) : crowd L (put x j u) + (if u=v then 3 else 0) +
      (if u=axis x j then 3 else 0) ≤ 4 := by
    by_cases e : u=v
    · subst u;rw [ite_eq_left rfl,ite_eq_right nv];omega
    rw [ite_eq_right e]
    by_cases b : u=axis x j
    · subst u;rw [put_back,ite_eq_left rfl];omega
    have a := (data f Y).2.2.1 (put x j u) (by rw [h];exact nx) (by rw [put_twice];exact Ne.symm eq)
    rw [ite_eq_right b]
    have := t u;unfold hot at a;split at a <;> omega
  have := ub none;have := ub (some 0);have := ub (some 1);have := ub (some 2)
  have := pay v;have := pay (axis x j)
  simp only [allAt,sum4,sum3] at *
  omega

theorem skip230 (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L)=0) (s2 : subtotal K (single L)=2)
    (t : 12*subtotal K (occupied L) ≤ 10*subtotal K (emptyAt L)+6*subtotal K (single L)+4) :
    subtotal K (emptyAt L) ≠ 230 := by
  intro z
  have f : Hard L K a i := ⟨h,w,s,m,z,s2,t⟩
  obtain ⟨x,y,diff,px,py⟩ := double (fun t => K t * single L t)
    (by intro t;have := s.binary t; unfold single;split <;> simp <;>omega) (Nat.le_of_eq s2.symm)
  have one (x) (p : K x * single L x=1) : ∃ j, One L K x j := by
    have n : K x ≠ 0 := fun e => by simp [e] at p
    have c : 0<count L x ∧ crowd L x≤1 := by unfold single at p;split at p <;> grind
    cases s.connected x n with
    | here => exact ⟨i,n,c,s.direction⟩
    | step _ b u => exact ⟨_,n,c,keep b u⟩
  obtain ⟨j,X⟩ := one x px
  obtain ⟨k,Y⟩ := one y py
  have ne : k≠j := by intro e;subst k;exact apart f X Y diff
  have ck : component L i k=1 := ite_eq_left (same_component
    ((fixed_outside f.s.direction (f.s.connected _ Y.n)).2 k Y.g).symm)
  have cj : component L i j=1 := ite_eq_left (same_component
    ((fixed_outside f.s.direction (f.s.connected _ X.n)).2 j X.g).symm)
  have big := (margin h w s m (by omega) t j cj).2.2.2 k ck ne
    (data f X).1 (data f Y).1 (paired f X Y ne)
  obtain ⟨u,v,d,a,b⟩ := double (fun x => K x * hot L x)
    (by intro t;have := s.binary t;unfold hot;split <;> simp <;>omega) big
  have eq {r l} (A : One L K r l) {u} (p : K u * hot L u=1) : put u l none = put r l none := by
    apply Classical.byContradiction;intro no
    have := (data f A).2.2.1 u (by intro e;simp [e] at p) no
    simp [this] at p
  apply d
  apply ext_row
  intro l
  by_cases e : j=l
  · subst l
    have q := congrArg (fun c => axis c j) ((eq Y a).trans (eq Y b).symm)
    simpa only [axis_put_other _ _ _ _ ne] using q
  have q := congrArg (fun c => axis c l) ((eq X a).trans (eq X b).symm)
  simpa only [axis_put_other _ _ _ _ e] using q

end Ternary.Active.Refine.Foot.Offset.SurgeT.Pair
