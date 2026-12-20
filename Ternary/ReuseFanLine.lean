import Ternary.CarrierJoint

/-! Only lines with an unshared star hole need a premium. Lines with
a tied hole cover the smaller debt from their ordinary receipts. -/
namespace Ternary.Active.Refine.Foot.Offset.Carrier.FF
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d}
  {K : Window d → Nat}

noncomputable def primary (L : List (Box d)) (x : Window d) (i : Fin d) :=
  if count L (put x i none) = 0 ∧ crowd L (put x i none) = 1 then vote L x i else 0

noncomputable def stars (L : List (Box d)) (x : Window d) :=
  sumI (primary L x)

noncomputable def income (L : List (Box d)) (i : Fin d) (x : Window d) :=
  basic L x * vote L x i + premium L x * primary L x i

private theorem many_costs (p q v r : Nat) (_lp : 1 ≤ p) (pv : p ≤ q) (qv : q ≤ v)
    (hv : v ≤ 5) (hr : 2 ≤ r) (cap : p + q + v ≤ r + 10)
    (x : Nat) (price : x = 60/r ∧ 1 ≤ r ∧ r ≤ 5) :
    2*x ≤ ordinary p + ordinary q + ordinary v := by
  have := Refine.price price
  unfold ordinary
  repeat' first | omega | split

theorem line (h : Double L) (w : Five L) (i : Fin d) (x : Window d) :
    allAt i (owe L i) x ≤ allAt i (income L i) x + 56 * allAt i (extra L i) x := by
  by_cases p : count L (put x i none) = 0 ∧ crowd L (put x i none) ≠ 1
  · by_cases e : serves L i x
    case neg =>
      have no (t) : ¬ serves L i (put x i t) := fun p =>
        e (by simpa only [put_twice,put_back] using keep p (axis x i))
      simp [owe,pay,vote,no,allAt,sum4,sum3]
    let a : Cut := none
    have z : count L (put x i a) = 0 := p.1
    let y := fun v => put x i v
    obtain ⟨b,c,v,j,k,r⟩ := arrange (fun v => crowd L (y v)) a
    have zero : count L (y a) = 0 := z
    have u := odd_unique h i x e.1.1
    rw [allAt,←r] at u
    rw [allAt,allAt,allAt,←r,←r,←r]
    have ea : emptyAt L (put x i a) = 1 := by simp [emptyAt,z]
    rw [ea] at u
    have pos (t) (nz : emptyAt L (put x i t) = 0) :
        2 ≤ count L (y t) ∧ owe L i (put x i t) = 0 := by
      have s := (on_line h i x t).2
      unfold y
      constructor
      · unfold emptyAt at nz; split at nz <;> omega
      simp [owe,nz]
    obtain ⟨pb,zb⟩ := pos b (by omega)
    obtain ⟨pc,zc⟩ := pos c (by omega)
    obtain ⟨pv,zv⟩ := pos v (by omega)
    have aeq : owe L i (put x i a) = 2 * pay L i (y a) := by simp [owe,ea,y]
    rw [aeq,zb,zc,zv]
    have u (t) := Refine.weight w (keep e t)
    have g (t) (n : 2 ≤ count L (y t)) :
        ordinary (crowd L (y t)) ≤ income L i (y t) := by
      have f : vote L (y t) i = 1 := ite_eq_left (keep e t)
      have o : ordinary (crowd L (y t)) ≤ 40 := by
        unfold ordinary; repeat' first | omega | split
      unfold income basic
      rw [f,Nat.mul_one]
      split <;> omega
    have db := g b pb
    have dc := g c pc
    have dv := g v pv
    have q := Refine.pressure (y a) (keep e a) zero
    have t := joint_count (keep e a)
    have := w i
    unfold y at q
    simp only [allAt,put_twice] at q
    rw [← r] at q
    have cap : crowd L (y b) + crowd L (y c) + crowd L (y v) ≤ crowd L (y a) + 10 := by
      unfold y; omega
    have hi : 2 ≤ crowd L (y a) := by
      have v := (u a).2.1
      have ne : crowd L (y a) ≠ 1 := p.2
      unfold y at *; omega
    have low := many_costs _ _ _ _ (u b).2.1 j k (u v).2.2 hi cap _ (u a)
    unfold y at *; omega
  have eq (t : Cut) : income L i (put x i t) = Carrier.income L i (put x i t) := by
    by_cases z : count L (put x i none) = 0
    · have b : crowd L (put x i none) = 1 := Classical.byContradiction fun h => p ⟨z,h⟩
      simp [income,Carrier.income,primary,Carrier.primary,put_twice,z,b]
    simp [income,Carrier.income,primary,Carrier.primary,put_twice,z]
  simpa only [allAt,sum4,sum3,eq] using Carrier.line h w i x

end Ternary.Active.Refine.Foot.Offset.Carrier.FF
