import Ternary.OffsetClearing

/-! Prefer lines whose hole is the star. These can cross at a light
position only when *both* physical carriers have a pair side there. -/
namespace Ternary.Active.Refine.Foot.Offset.Carrier
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d}

private theorem leak (h : Double L) (hi : serves L i x) (z : count L x = 0)
    (one : crowd L x = 1) (ns : axis x i ≠ none) : extra L i x = 1 := by
  classical
  have eq : many L (rank L) i x = 1 := by
    rw [←one]
    change sumI (fun j => if rank L j = rank L i then field L j x % 2 else 0) = sumI (vote L x)
    apply congrArg sumI
    funext j
    by_cases e : serves L j x
    · have b := Nat.le_antisymm (e.1.2 i hi.1.1) (hi.1.2 j e.1.1)
      simp [vote,e,b,e.1.1]
    by_cases b : rank L j = rank L i
    · have f : field L j x % 2 ≠ 1 := by
        intro c
        exact e ⟨⟨c,fun k hk => by rw [b]; exact hi.1.2 k hk⟩,axis x j,by rw [put_back,z]⟩
      simp [vote,e,b]; omega
    simp [vote,e,b]
  apply ite_eq_left
  refine ⟨hi,z,one,i,hi.1,eq,?_⟩
  apply Classical.byContradiction; intro no
  have ht (j) : term L x j % 2 = (0:Nat)%2 := by
    by_cases e : j=i
    · subst j; simp [term,ns]
    have no2 : field L j x % 2 ≠ 1 := by
      intro f
      rcases Nat.eq_or_lt_of_le (hi.1.2 j f) with b|b
      · have hb : serves L j x := ⟨⟨f,fun k hk => by rw [←b]; exact hi.1.2 k hk⟩,axis x j,by rw [put_back,z]⟩
        have u : sumI (fun k => (if k=i then 1 else 0) + (if k=j then 1 else 0)) ≤ crowd L x := by
          apply sumI_mono; intro k
          by_cases q : k=i
          · subst k; simp [vote,hi,Ne.symm e]
          by_cases r : k=j
          · subst k; simp [vote,hb,e]
          simp [q,r]
        rw [sumI_add,sumI_delta,sumI_delta,one] at u; omega
      exact no ⟨j,f,b⟩
    unfold term; split <;> omega
  have zero : carry L x = 0 := by
    have := mod_sum (g:=fun _ => 0) ht; rw [sumI_zero] at this; exact this
  have hc : count L x % 4 + 2*carry L x = 2 := carry_formula h x
  rw [z,zero] at hc; contradiction

def ordinary (t : Nat) := if t ≤ 3 then 40 else if t = 4 then 20 else 12

noncomputable def basic (L : List (Box d)) (x : Window d) :=
  if count L x = 2 then ordinary (crowd L x) else 24 * (count L x - 1)

noncomputable def premium (L : List (Box d)) (x : Window d) :=
  if count L x = 2 then 40 - ordinary (crowd L x) else 0

noncomputable def primary (L : List (Box d)) (x : Window d) (i : Fin d) :=
  if count L (put x i none) = 0 then vote L x i else 0

noncomputable def stars (L : List (Box d)) (x : Window d) :=
  sumI (primary L x)

noncomputable def income (L : List (Box d)) (i : Fin d) (x : Window d) :=
  basic L x * vote L x i + premium L x * primary L x i

noncomputable def owe (L : List (Box d)) (i : Fin d) (x : Window d) :=
  2 * pay L i x * emptyAt L x

private theorem costs (p q v r : Nat) (_lp : 1 ≤ p) (pv : p ≤ q) (qv : q ≤ v)
    (hv : v ≤ 5) (hr : 1 ≤ r) (cap : p + q + v ≤ r + 10) :
    64 ≤ ordinary p + ordinary q + ordinary v ∨ 2 ≤ r := by
  unfold ordinary
  repeat' first | omega | split

private theorem many_costs (p q v r : Nat) (_lp : 1 ≤ p) (pv : p ≤ q) (qv : q ≤ v)
    (hv : v ≤ 5) (hr : 2 ≤ r) (cap : p + q + v ≤ r + 10)
    (x : Nat) (price : x = 60/r ∧ 1 ≤ r ∧ r ≤ 5) :
    2*x ≤ ordinary p + ordinary q + ordinary v := by
  have := Refine.price price
  unfold ordinary
  repeat' first | omega | split

theorem line (h : Double L) (w : Five L) (i : Fin d) (x : Window d) :
    allAt i (owe L i) x ≤ allAt i (income L i) x + 56 * allAt i (extra L i) x := by
  by_cases e : serves L i x
  · obtain ⟨a,z⟩ := e.2
    let y := fun v => put x i v
    obtain ⟨b,c,v,j,k,r⟩ := arrange (fun v => crowd L (y v)) a
    have zero : count L (y a) = 0 := z
    have u := odd_unique h i x e.1.1
    have hm := Corner.line_mod h x i
    rw [e.1.1] at hm
    rw [allAt,←r] at u hm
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
    have bound := min_pay (u a)
    have g (t) (n : 2 ≤ count L (y t)) :
        ordinary (crowd L (y t)) ≤ income L i (y t) ∧
        24 * (count L (y t) - 1) ≤ income L i (y t) + 12 ∧
        (count L (put x i none) = 0 → 40 ≤ income L i (y t)) := by
      have f : vote L (y t) i = 1 := ite_eq_left (keep e t)
      have e' : put (y t) i none = put x i none := put_twice _ _ _ _
      unfold income basic premium primary
      rw [f,Nat.mul_one,e']
      by_cases zz : count L (put x i none) = 0 <;>
        simp only [zz,ite_true,ite_false,Nat.mul_one,Nat.mul_zero,true_implies,false_implies,and_true] <;>
        unfold ordinary <;> repeat' first | omega | split
    have db := g b pb
    have dc := g c pc
    have dv := g v pv
    by_cases st : count L (put x i none) = 0
    · have := db.2.2 st; have := dc.2.2 st; have := dv.2.2 st
      unfold y at *; omega
    by_cases big : 10 ≤ count L (y b) + count L (y c) + count L (y v)
    · unfold y at *; omega
    have q := Refine.pressure (y a) (keep e a) zero
    have t := joint_count (keep e a)
    have := w i
    unfold y at q
    simp only [allAt,put_twice] at q
    rw [← r] at q
    have cap : crowd L (y b) + crowd L (y c) + crowd L (y v) ≤ crowd L (y a) + 10 := by
      unfold y; omega
    by_cases one : crowd L (y a) = 1
    · have no : axis (y a) i ≠ none := by
        rw [show axis (y a) i = a from axis_put_self _ _ _]
        intro eq; subst a; contradiction
      have l := leak h (keep e a) z one no
      have low := costs _ _ _ _ (u b).2.1 j k (u v).2.2 (u a).2.1 cap
      unfold y at *; omega
    have hi : 2 ≤ crowd L (y a) := by have := (u a).2.1; unfold y at *; omega
    have low := many_costs _ _ _ _ (u b).2.1 j k (u v).2.2 hi cap _ (u a)
    unfold y at *; omega
  have no (t) : ¬ serves L i (put x i t) := fun p =>
    e (by simpa only [put_twice,put_back] using keep p (axis x i))
  simp [owe,pay,vote,no,allAt,sum4,sum3]

end Ternary.Active.Refine.Foot.Offset.Carrier
