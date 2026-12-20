import Ternary.IslandCredit
import Ternary.SoloLineEnd

/-! At least ten price units escape in every productive island.
With fewer than twenty unused units, a maximum line always has
a pure crossing in each transverse direction of the component. -/
namespace Ternary.Active.Refine.Foot.Offset.Toll
open Chart Lower Corner Cascade
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}

theorem local_min (h : Double L) (w : Five L) (s : Island L K a i) :
    10 ≤ subtotal K (spare L) := by
  apply Nat.le_of_not_lt; intro low
  have m := exact_island w s low
  have q := balance L K
  have z : subtotal K (spare L) = 0 := by omega
  have cl {x j} (n : K x ≠ 0) (p : serves L j x) (u) : K (put x j u) ≠ 0 := by
    rw [s.closed _ _ p]; exact n
  apply SoloLine.impossible (K:=fun x => K x ≠ 0) h w cl _ (by rw [s.root]; decide) s.direction
  intro x j n p
  obtain ⟨u,zu⟩ := p.2
  have e := point_lower (fun y => K y * spare L y) (put x j u)
  rw [s.closed _ _ p,show K x=1 by have := s.binary x; omega,Nat.one_mul] at e
  have b : spare L (put x j u) = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans e (Nat.le_of_eq z))
  obtain ⟨py,v⟩ := pure_of_small zu (keep p u) (by omega)
  have t : u=none := (axis_put_self x j u).symm.trans py.2.1
  subst u; exact ⟨py,by omega⟩

private theorem two_points {y : Window d} (ne : x ≠ y) (g : Window d → Nat) :
    g x + g y ≤ census 1 1 g := by
  let P (v) := if v=x then g v else 0
  let Q (v) := if v=x then 0 else g v
  have b (v) : P v + Q v = g v := by unfold P Q; split <;> omega
  have e := congrArg (census 1 1) (funext b)
  rw [census_add] at e
  rw [←e]
  simpa [P,Q,Ne.symm ne] using Nat.add_le_add (point_lower P x) (point_lower Q y)

def Top (L : List (Box d)) (j : Fin d) (x : Window d) :=
  pure L j x ∧ 9 ≤ actual L j x

theorem transverse (w : Five L) (s : Island L K a i)
    (low : subtotal K (spare L) < 20) (n : K x ≠ 0) (p : Top L j x)
    (ne : j ≠ k) (eq : rank L j = rank L k) :
    axis x k ≠ none ∧ field L j (put x k none) % 2 = 0 := by
  have pair : ∃ b c : Fin 3, b ≠ c ∧ serves L k (put x j (some b)) ∧
      serves L k (put x j (some c)) := by
    have u := SoloLine.twice w p.1 p.2 ne eq (b:=0) (c:=1) (f:=2) (by unfold Triple; decide)
    by_cases z : serves L k (put x j (some 0))
    · by_cases y : serves L k (put x j (some 1))
      · exact ⟨0,1,by decide,z,y⟩
      refine ⟨0,2,by decide,z,?_⟩
      apply Classical.byContradiction; intro t; simp [vote,z,y,t] at u
    have h : serves L k (put x j (some 1)) := by
      apply Classical.byContradiction; intro t
      simp [vote,z,t] at u; split at u <;> omega
    refine ⟨1,2,by decide,h,?_⟩
    apply Classical.byContradiction; intro t; simp [vote,z,h,t] at u
  obtain ⟨b,c,bc,hb,hc⟩ := pair
  obtain ⟨u,zu⟩ := hb.2
  obtain ⟨v,zv⟩ := hc.2
  have diff : put (put x j (some b)) k u ≠ put (put x j (some c)) k v := by
    intro t
    have e := congrArg (fun y => axis y j) t
    simp only [axis_put_other _ _ _ _ (Ne.symm ne),axis_put_self,Option.some.injEq] at e
    exact bc e
  have l := two_points diff (fun y => K y * spare L y)
  rw [s.closed _ _ hb,s.closed _ _ hc,s.closed _ _ p.1.1.1,s.closed _ _ p.1.1.1,
    show K x=1 by have := s.binary x; omega,Nat.one_mul,Nat.one_mul] at l
  have both (t : Fin 3) (r : Cut) (h : serves L k (put x j (some t)))
      (z : count L (put (put x j (some t)) k r) = 0)
      (e : spare L (put (put x j (some t)) k r) < 10) :
      axis x k ≠ none ∧ field L j (put x k none) % 2 = 0 := by
    have py := (pure_of_small z (keep h r) e).1
    have rr : r=none := (axis_put_self _ _ _).symm.trans py.2.1
    subst r
    constructor
    · intro star
      have t0 := pos_of_pure p.1 t
      rw [put_comm _ _ _ _ _ ne,←star,put_back] at z; omega
    have ev : field L j (put (put x j (some t)) k none) % 2 ≠ 1 :=
      fun o => ne (py.2.2 j o)
    rw [put_comm _ _ _ _ _ ne,field_self] at ev
    omega
  unfold subtotal at low
  by_cases small : spare L (put (put x j (some b)) k u) < 10
  · exact both b u hb zu small
  exact both c v hc zv (by omega)

noncomputable def mark (L : List (Box d)) (K : Window d → Nat) (j : Fin d) (x : Window d) :=
  if K x ≠ 0 ∧ Top L j x then 1 else 0

theorem cap_two (w : Five L) (s : Island L K a i) (low : subtotal K (spare L) < 20)
    (ne : j ≠ k) (eq : rank L j = rank L k) (x : Window d) :
    allAt k (mark L K j) x ≤ 2 := by
  by_cases b : ∃ u, K (put x k u) ≠ 0 ∧ Top L j (put x k u)
  · obtain ⟨u,n,p⟩ := b
    have ev := (transverse w s low n p ne eq).2
    rw [put_twice,field_line _ _ _ _ ne,sum3] at ev
    have m (v) : mark L K j (put x k v) ≤ field L j (put x k v) % 2 := by
      unfold mark; split
      · next t => exact Nat.le_of_eq t.2.1.1.1.1.1.symm
      exact Nat.zero_le _
    have e : mark L K j (put x k none) = 0 := by
      have := m none; rw [field_line _ _ _ _ ne,sum3] at this; omega
    have := m (some 0); have := m (some 1); have := m (some 2)
    rw [allAt,sum4,sum3,e]; omega
  have z (u) : mark L K j (put x k u) = 0 := ite_eq_right (fun h => b ⟨u,h⟩)
  simp [allAt,sum4,sum3,z]

end Ternary.Active.Refine.Foot.Offset.Toll
