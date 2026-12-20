import Ternary.DualRelay

/-! Two-stage tariffs. A star hole gains the full 120 from any one
of its starred productive lines; the other lines need no such price. -/
namespace Ternary.Active.Refine.Foot.Offset.Dual
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {K : Window d → Nat}

open Carrier

def floorPay (r : Nat) := if r = 1 then 64 else if r = 2 then 51 else if r = 3 then 40 else 30

def ordinary (t : Nat) := if t ≤ 1 then 40 else if t = 2 then 36 else if t = 3 then 30
  else if t = 4 then 17 else 12

noncomputable def basic (L : List (Box d)) (x : Window d) :=
  if count L x = 2 then ordinary (crowd L x) else 21 * count L x - 30

noncomputable def premium (L : List (Box d)) (x : Window d) :=
  if count L x = 2 then 40 - ordinary (crowd L x) else 0

noncomputable def income (L : List (Box d)) (i : Fin d) (x : Window d) :=
  basic L x * vote L x i + premium L x * primary L x i

noncomputable def owe (L : List (Box d)) (i : Fin d) (x : Window d) :=
  (if axis x i = none then 120 else floorPay (crowd L x)) * vote L x i * emptyAt L x

private theorem costs (p q v r : Nat) (_lp : 1 ≤ p) (pv : p ≤ q) (qv : q ≤ v)
    (hv : v ≤ 5) (_hr : 1 ≤ r) (cap : p + q + v ≤ r + 10) :
    floorPay r ≤ ordinary p + ordinary q + ordinary v := by
  unfold floorPay ordinary
  repeat' first | omega | split

private theorem lower (t : Nat) : 12 ≤ ordinary t ∧ ordinary t ≤ 40 := by
  unfold ordinary; repeat' first | omega | split

theorem line (h : Double L) (w : Five L) (i : Fin d) (x : Window d) :
    allAt i (owe L i) x ≤ allAt i (income L i) x := by
  by_cases e : serves L i x
  · obtain ⟨a,z⟩ := e.2
    let y := fun v => put x i v
    obtain ⟨b,c,v,j,k,r⟩ := arrange (fun v => crowd L (y v)) a
    have zero : count L (y a) = 0 := z
    have u := odd_unique h i x e.1.1
    have hm := Corner.line_mod h x i
    rw [e.1.1] at hm
    rw [allAt,←r] at u hm
    rw [allAt,allAt,←r,←r]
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
    have aeq : owe L i (put x i a) =
        (if a = none then 120 else floorPay (crowd L (y a))) := by
      simp [owe,ea,y,vote,keep e a,axis_put_self]
    rw [aeq,zb,zc,zv]
    have u (t) := Refine.weight w (keep e t)
    have bound : floorPay (crowd L (y a)) ≤ 120 := by unfold floorPay; repeat' first | omega | split
    have g (t) (n : 2 ≤ count L (y t)) :
        ordinary (crowd L (y t)) ≤ income L i (y t) ∧
        21 * count L (y t) ≤ income L i (y t) + 30 ∧
        (count L (put x i none) = 0 → 40 ≤ income L i (y t)) := by
      have f : vote L (y t) i = 1 := ite_eq_left (keep e t)
      have e' : put (y t) i none = put x i none := put_twice _ _ _ _
      have ev : count L (y t) % 2 = 0 := (on_line h i x t).2
      have := lower (crowd L (y t))
      unfold income basic premium primary
      rw [f,Nat.mul_one,e']
      by_cases zz : count L (put x i none) = 0 <;>
        simp only [zz,ite_true,ite_false,Nat.mul_one,Nat.mul_zero,true_implies,false_implies,and_true] <;>
        repeat' first | omega | split
    have db := g b pb
    have dc := g c pc
    have dv := g v pv
    by_cases st : count L (put x i none) = 0
    · have := db.2.2 st; have := dc.2.2 st; have := dv.2.2 st
      unfold y at *; split <;> omega
    by_cases big : 10 ≤ count L (y b) + count L (y c) + count L (y v)
    · unfold y at *; split <;> omega
    have ne : a ≠ none := by intro eq; subst a; contradiction
    rw [ite_eq_right ne]
    have q := Refine.pressure (y a) (keep e a) zero
    have t := joint_count (keep e a)
    have := w i
    unfold y at q
    simp only [allAt,put_twice] at q
    rw [← r] at q
    have cap : crowd L (y b) + crowd L (y c) + crowd L (y v) ≤ crowd L (y a) + 10 := by
      unfold y; omega
    have low := costs _ _ _ _ (u b).2.1 j k (u v).2.2 (u a).2.1 cap
    unfold y at *; omega
  have no (t) : ¬ serves L i (put x i t) := fun p =>
    e (by simpa only [put_twice,put_back] using keep p (axis x i))
  simp [owe,vote,no,allAt,sum4,sum3]

end Ternary.Active.Refine.Foot.Offset.Dual
