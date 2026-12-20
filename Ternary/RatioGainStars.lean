import Ternary.RatioGain
import Ternary.AdaptTickets
/-! Only crossings on a star (a letter-hole line) pay for maximal
lines outside the ordinary part of the component fibre. -/
namespace Ternary.Active.Refine.Foot.Offset.RG
open Chart Lower Corner Cascade Toll Toll.Contact
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}


noncomputable def starLine (L : List (Box d)) (j : Fin d) (x : Window d) :=
  if axis x j = none then occupied L x * vote L x j else 0

noncomputable def starFee (L : List (Box d)) (K : Window d → Nat) (x : Window d) :=
  K x * sumI (fun j => starLine L j x)

theorem stars (h : Double L) (w : Five L) (s : Island L K a i) :
    10 * census 1 1 (starFee L K) ≤ subtotal K (spare L) + 40 * subtotal K (multiple L) := by
  let D x := if 10 ≤ spare L x then 1 else 0
  let charge j x := D x * vote L x j
  have row (j) : subtotal K (starLine L j) ≤ subtotal K (charge j) := by
    apply along_closed s.closed j
    · intro x p; simp [starLine,vote,p]
    intro x
    have e : allAt j (starLine L j) x = occupied L (put x j none) * vote L (put x j none) j := by
      simp [allAt,sum4,sum3,starLine,axis_put_self]
    rw [e]
    by_cases a : serves L j (put x j none)
    · by_cases z : count L (put x j none)=0
      · simp [occupied,z]
      obtain ⟨u,zu⟩ := a.2
      rw [put_twice] at zu
      have b := keep a u
      rw [put_twice] at b
      have out : 10 ≤ spare L (put x j u) := by
        apply Nat.le_of_not_lt
        intro l
        have p := (pure_of_small zu b (by omega)).1
        have t : u=none := (axis_put_self _ _ _).symm.trans p.2.1
        subst u; contradiction
      have m := Adapt.all_ge j (charge j) x u
      simpa [charge,D,out,vote,b,a,occupied,z] using m
    simp [vote,a]
  have m := sumI_mono row
  unfold subtotal at m
  rw [←census_sumI 1 1 (fun j x => K x * starLine L j x),
    ←census_sumI 1 1 (fun j x => K x * charge j x)] at m
  simp only [charge,sumI_mul] at m
  have bound (x) : 10*(K x * (D x * sumI (vote L x))) ≤
      K x * spare L x + 40*(K x * multiple L x) := by
    change 10*(K x * (D x * crowd L x)) ≤ _
    rw [Nat.mul_left_comm 10,Nat.mul_left_comm 40,← Nat.mul_add]
    apply Nat.mul_le_mul_left
    by_cases z : 10 ≤ spare L x
    · have zero : count L x=0 := by
        have := account L x
        unfold emptyAt at this; split at this <;> omega
      obtain ⟨j,p⟩ := live_at h zero
      have := crowd_size w p
      simp [D,z,multiple,zero]; split <;> omega
    simp [D,z]
  have b := census_mono 1 1 bound
  rw [census_add,census_mul,census_mul] at b
  unfold starFee subtotal; omega

noncomputable def outside (L : List (Box d)) (_K : Window d → Nat)
    (i : Fin d) (a x : Window d) := if base L i a x then 0 else Contact.price L x

theorem transfer (w : Five L) (s : Island L K a i) (e : Contact.edge L K j x ≠ 0)
    (b : ¬ base L i a x) :
    2 ≤ allAt j (fun y => starFee L K y * Contact.edge L K j y) x := by
  obtain ⟨n,u,p,r,_⟩ := top_edge s e
  obtain ⟨k,ck,sk⟩ : ∃ k, component L i k ≠ 0 ∧ axis x k = none := by
    apply Classical.byContradiction; intro no
    apply b; intro k; split
    · exact s.fixed x (by omega) k (by assumption)
    exact fun z => no ⟨k,by assumption,z⟩
  have jk : j ≠ k := by intro eq; subst k; contradiction
  have rk := (relation s e).1.trans (rank_eq ck)
  have two := SoloLine.twice w p.1 p.2 jk rk (b:=0) (c:=1) (f:=2) (by unfold Triple; decide)
  simp only [put_twice] at two
  have c (z : Fin 3) :
      vote L (put x j (some z)) k ≤ starFee L K (put x j (some z)) * Contact.edge L K j (put x j (some z)) := by
    have t := pos_of_pure p.1 z
    rw [put_twice] at t
    have r : Contact.edge L K j (put x j (some z)) = 1 := by
      simp [Contact.edge,axis_put_self,put_twice,mark,p,s.closed _ _ u,n]
    rw [r,Nat.mul_one,starFee,s.closed _ _ u,n,Nat.one_mul]
    apply Nat.le_trans _ (sumI_ge _ k)
    simp [starLine,axis_put_other _ _ _ _ jk,sk,occupied,t]
  have := c 0; have := c 1; have := c 2
  rw [allAt,sum4,sum3]; omega

theorem nonordinary (w : Five L) (s : Island L K a i) :
    census 1 1 (fun x => outside L K i a x * V L K x) ≤ 15*census 1 1 (starFee L K) := by
  let U j x := outside L K i a x * Contact.edge L K j x
  let H j x := starFee L K x * Contact.edge L K j x
  have row (j x) : allAt j (U j) x ≤ 5 * allAt j (H j) x := by
    by_cases e : ∃ v, U j (put x j v) ≠ 0
    · obtain ⟨v,n⟩ := e
      let y := put x j v
      have ne : Contact.edge L K j y ≠ 0 := by intro t; simp [U,show Contact.edge L K j (put x j v)=0 from t] at n
      have o : ¬ base L i a y := fun q => by simp [U,outside,show base L i a (put x j v) from q] at n
      have m := transfer w s ne o
      simp only [y,allAt,sum4,sum3,put_twice] at m
      have p := (top_edge s ne).2.2.1
      obtain ⟨b,c,f,r,g,t,l⟩ := SoloLine.triple344 w p.1 p.2
      simp only [y,put_twice] at g t l
      have cost : allAt j (U j) x ≤ 10 := by
        rw [allAt,reorder r]
        have z : U j (put x j none)=0 := by simp [U,Contact.edge,axis_put_self]
        have cap (v : Fin 3) : U j (put x j (some v)) ≤ Contact.price L (put x j (some v)) := by
          unfold U outside Contact.edge mark; split <;> split <;> simp <;> split <;> simp
        have a3 := cap f
        have a1 := cap b; have a2 := cap c
        simp [Contact.price,g,t] at a1 a2
        simp [Contact.price,l] at a3
        omega
      simp only [allAt,sum4,sum3,H] at cost ⊢
      omega
    have z (v) : U j (put x j v) = 0 := Classical.byContradiction fun t => e ⟨v,t⟩
    simp [allAt,sum4,sum3,z]
  have r (j) : census 1 1 (U j) ≤ 5 * census 1 1 (H j) := by
    have e := census_mono 1 1 (row j)
    rw [average,census_mul,average] at e
    omega
  have lim (x) : starFee L K x * V L K x ≤ 3 * starFee L K x := by
    rw [Nat.mul_comm]
    by_cases n : starFee L K x = 0
    · simp [n]
    apply Nat.mul_le_mul_right
    by_cases v : V L K x = 0
    · omega
    obtain ⟨t,m,r⟩ := band w s v
    have cap (j) : Contact.edge L K j x + starLine L j x ≤ vote L x j := by
      by_cases c : axis x j = none
      · simp [starLine,Contact.edge,c,occupied,m]
      have := clip s x j
      simpa [starLine,c,t,m,occupied] using this
    have a := sumI_mono cap
    rw [sumI_add] at a
    change V L K x + _ ≤ crowd L x at a
    rw [starFee,t,Nat.one_mul] at n
    omega
  have e := sumI_mono r
  rw [sumI_mul,←census_sumI 1 1 U,←census_sumI 1 1 H] at e
  simp only [H,U,sumI_mul] at e
  have b := census_mono 1 1 lim
  rw [census_mul] at b
  unfold V at *
  omega

theorem global_cap (h : Double L) (w : Five L) (s : Island L K a i) :
    20 * subtotal K (emptyAt L) ≤ 5832 + 13*subtotal K (spare L) + 120*subtotal K (multiple L) := by
  have row (x) : W L K x ≤ 12*omegaV L i a x + outside L K i a x * V L K x := by
    by_cases b : base L i a x
    · simpa [omegaV,b,outside] using (budget w s x).1
    simp [omegaV,b,outside,W]
  have e := census_mono 1 1 row
  rw [census_add,census_mul,(Contact.tally (K:=K) w).2] at e
  have := vol a w i
  have := stars h w s
  have := nonordinary w s
  have := defect h w s
  omega

end Ternary.Active.Refine.Foot.Offset.RG
