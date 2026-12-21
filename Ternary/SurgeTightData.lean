import Ternary.SurgeTightDual
namespace Ternary.Active.Refine.Foot.Offset.SurgeT.Pair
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

structure Hard (L : List (Box d)) (K : Window d → Nat) (a : Window d) (i : Fin d) : Prop where
  h : Double L
  w : Five L
  s : Island L K a i
  m : subtotal K (multiple L)=0
  z : subtotal K (emptyAt L)=230
  s2 : subtotal K (single L)=2
  t : 12*subtotal K (occupied L) ≤ 10*subtotal K (emptyAt L)+6*subtotal K (single L)+4

structure One (L : List (Box d)) (K : Window d → Nat) (x : Window d) (j : Fin d) : Prop where
  n : K x≠0
  p : 0<count L x ∧ crowd L x ≤ 1
  g : serves L j x

variable (f : Hard L K a i)
include f

theorem data (a0 : One L K x j) :
    12*lines L K j + subtotal K (hot L) = sumI (meet L K j)+2 ∧
    10 + subtotal K (hot L) ≤ allAt j (crowd L) x ∧
    (∀ y, K y ≠ 0 → put y j none ≠ put x j none → hot L y=0) ∧
    (∀ y, K y ≠ 0 → put y j none ≠ put x j none → serves L j y → allAt j (crowd L) y=12) := by
  have w := f.w
  have s := f.s
  have m := f.m
  obtain ⟨n,p,g⟩ := a0
  have cj : component L i j=1 := ite_eq_left (same_component ((fixed_outside s.direction (s.connected x n)).2 j g).symm)
  have bound := (margin f.h w s m (by rw [f.z];decide) f.t j cj).1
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
  obtain ⟨v,z⟩ := g.2
  have ny : K (put x j v)≠0 := by rw [s.closed _ _ g];exact n
  have sy := solo w s m ny z (keep g v)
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
  let H y := if axis y j=none then allAt j (fun t => K t * hot L t) y else 0
  have sumH : census 1 1 H = subtotal K (hot L) := pin _ _
  have hx : H (put x j none) = allAt j (hot L) x := by
    simp [H,axis_put_self,allAt,put_twice,s.closed x j g,show K x=1 by have := s.binary x;omega]
  have hp := point_lower H (put x j none)
  rw [sumH,hx] at hp
  have q := point_lower D (put x j v)
  have t := a (put x j v)
  rw [show holeAt L K j (put x j v)=1 by simp [holeAt,vote,keep g,emptyAt,z,show K (put x j v)=1 by have := s.binary (put x j v);omega],Nat.one_mul,
      show allAt j (crowd L) (put x j v) = allAt j (crowd L) x by simp [allAt,put_twice]] at t
  unfold lines at bound ⊢
  refine ⟨by omega,by omega,?_,?_⟩
  · intro y ny eq
    have hh := HubTight.two eq H
    rw [sumH,hx] at hh
    have l := Adapt.all_ge j (fun t => K t * hot L t) y (axis y j)
    rw [put_back,show K y=1 by have := s.binary y;omega,Nat.one_mul] at l
    have y0 : H (put y j none) = allAt j (fun t => K t * hot L t) y := by simp [H,axis_put_self,allAt,put_twice]
    rw [y0] at hh;omega
  intro y ny eq b
  obtain ⟨u,yz⟩ := b.2
  have diff : put y j u ≠ put x j v := by
    intro e;apply eq;simpa only [put_twice] using congrArg (fun t => put t j none) e
  have hh := HubTight.two diff D
  have y0 := a (put y j u)
  rw [show holeAt L K j (put y j u)=1 by simp [holeAt,vote,keep b,emptyAt,yz,s.closed _ _ b,show K y=1 by have := s.binary y;omega],Nat.one_mul,
      show allAt j (crowd L) (put y j u) = allAt j (crowd L) y by simp [allAt,put_twice]] at y0
  omega

theorem plain (a0 : One L K x j) (ne : k≠j) (ck : component L i k=1)
    (n : K y≠0) (e : put y j none ≠ put x j none) (g : serves L j y) :
    Contact.hits L j k y = 2 := by
  obtain ⟨u,z⟩ := g.2
  have n0 : K (put y j u)≠0 := by rw [f.s.closed _ _ g];exact n
  have G := keep g u
  have one := solo f.w f.s f.m n0 z G
  have mx := (data f a0).2.2.2 y n e g
  have lim (l) : Contact.hits L j l y ≤ 2*component L i l + 2*(if l=j then 1 else 0) := by
    by_cases c : component L i l=0
    · have off (u) : ¬serves L l (put y j u) := by
        intro b
        have p : K (put y j u)≠0 := by rw [f.s.closed _ _ g];exact n
        have : component L i l=1 := ite_eq_left (same_component ((fixed_outside f.s.direction (f.s.connected _ p)).2 l b).symm)
        omega
      simp [Contact.hits,allAt,sum4,sum3,vote,off]
    by_cases eq : l=j
    · subst l;simp [Contact.hits,allAt,sum4,sum3,vote,keep g];omega
    have p := voice _ G z l
    rw [show vote L (put y j u) l=0 from ite_eq_right (fun b => eq (High.only f.s f.m n0 z b G))] at p
    have : rival L j (put y j u) l≤1 := by unfold rival;split <;> decide
    simp only [Contact.hits,allAt,put_twice] at p ⊢
    omega
  have tot : sumI (fun l => Contact.hits L j l y) = 12 := by
    simp only [Contact.hits,allAt,sum4,sum3,sumI_add]
    exact mx
  have t := equalRow lim (by
    rw [sumI_add,sumI_mul,sumI_mul,sumI_delta,tot];have := f.w i;omega) k
  rwa [ck,ite_eq_right ne] at t

end Ternary.Active.Refine.Foot.Offset.SurgeT.Pair
