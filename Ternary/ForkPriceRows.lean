import Ternary.ForkExample
import Ternary.CrossIsland

/-! Read the exact local dividend prices on the leading-star slice
from the five-dimensional line tables. -/
namespace Ternary.Active.Refine.Cascade.Crossing.Test
open Lower Chart Outer Foot.Mixed
open scoped Classical

def kept (i : Fin 5) (k : Fin 6) := k ≠ 0 ∧ k ≠ i.succ
def hit (i k : Fin 5) (x : Window 5) :=
  if k=i then 0 else Foot.Mixed.flag k x
def deg (i : Fin 5) (x : Window 5) := sumI (fun k => hit i k x)
def occ (x : Window 5) := if fast x = 0 then 0 else 1
def cost (i : Fin 5) (x : Window 5) := occ x * (4 * (6 - deg i x))
def payback (i k : Fin 5) (x : Window 5) :=
  ((if fast x = 0 then 1 else 0) * hit i k x) *
    (allAt k (cost i) x - 36 / deg i x)
def cash (i : Fin 5) (x : Window 5) :=
  108 * (fast x - 1) - 3 * (cost i x * deg i x) +
    sumI (fun k => occ x * allAt k (payback i k) x)

theorem tail_odd (j : Fin 5) (w : Window 5) :
    field realCover j.succ (none,w) % 2 = 1 ↔ allAt j (count B) w = 6 := by
  have t := realLine j w
  have a (u) : (count B (put w j u) = 0 ∨ count B (put w j u) = 2) ∧
      2 * count B (put w j u) ≤ allAt j (count B) w :=
    ⟨zero_or_two _,Foot.doubled B j w u⟩
  have e := a none; have f := a (some 0); have g := a (some 1); have k := a (some 2)
  simp only [allAt,sum4,sum3] at *
  omega

theorem tail_serves (j : Fin 5) (x : Window 5) (q : allAt j (count B) x = 6) :
    serves realCover j.succ (none,x) := by
  have m (k) : rank realCover j.succ ≤ rank realCover k := by
    cases k using Fin.cases with
    | zero => exact Nat.le_of_lt (realStrict j)
    | succ k => exact Nat.le_of_eq (realRank j k)
  have t : ∃ u, count B (put x j u) = 0 := by
    apply Classical.byContradiction
    intro no
    have h (u) : count B (put x j u) = 2 :=
      (zero_or_two _).resolve_left (fun e => no ⟨u,e⟩)
    simp [allAt,sum4,sum3,h] at q
  obtain ⟨u,z⟩ := t
  exact ⟨⟨(tail_odd _ _).mpr q,fun k _ => m k⟩,u,(realStar _).trans z⟩

private theorem b_eq (i k : Fin 5) (x : Window 5) :
    Outer.bit realCover (kept i) (none,x) k.succ = hit i k x := by
  have v : Live realCover (kept i) k.succ (none,x) ↔
      k ≠ i ∧ allAt k (count B) x = 6 := by
    constructor
    · exact fun h => ⟨fun e => h.1.1.2 (congrArg Fin.succ e),(tail_odd _ _).mp h.1.2.1⟩
    rintro ⟨ne,q⟩
    have e := tail_serves _ _ q
    exact ⟨⟨⟨Fin.succ_ne_zero _,fun h => ne (Fin.succ_inj.mp h)⟩,e.1.1,
      fun a _ => e.1.2 a⟩,e.2⟩
  simp only [Outer.bit,v,hit,Foot.Mixed.flag_eq]
  by_cases p : k=i <;> simp [p]

private theorem no_top (i : Fin 5) (x : Window 6) :
    Outer.bit realCover (kept i) x 0 = 0 := ite_eq_right (fun h => h.1.1.1 rfl)

private theorem deg_eq (i : Fin 5) (x : Window 5) :
    degree realCover (kept i) (none,x) = deg i x := by
  unfold Outer.degree
  rw [sumI]
  erw [no_top i (none,x),Nat.zero_add]
  simp only [b_eq,deg]

private theorem cost_eq (i : Fin 5) (x : Window 5) :
    fee realCover (kept i) (none,x) = cost i x := by
  unfold Crossing.fee occupied
  rw [deg_eq,realStar,Foot.Mixed.count_eq]
  rfl

private theorem tip_eq (i k : Fin 5) (x : Window 5) :
    tip realCover (kept i) k.succ (none,x) = payback i k x := by
  have v : allAt k.succ (fee realCover (kept i)) (none,x) = allAt k (cost i) x := by
    change allAt k (fun y => fee realCover (kept i) (none,y)) x = _
    rw [funext (cost_eq i)]
  unfold Crossing.tip Outer.owner emptyAt
  rw [v,deg_eq,b_eq,realStar,Foot.Mixed.count_eq]
  rfl

theorem exact_price (i : Fin 5) (x : Window 5) :
    price realCover (kept i) (none,x) = cash i x := by
  have h (k : Fin 5) : allAt k.succ (tip realCover (kept i) k.succ) (none,x) =
      allAt k (payback i k) x := by
    change allAt k (fun y => tip realCover (kept i) k.succ (none,y)) x = _
    rw [funext (tip_eq i k)]
  have z (v) : tip realCover (kept i) 0 v = 0 := by simp [tip,owner,no_top]
  have zero : allAt 0 (tip realCover (kept i) 0) (none,x) = 0 := by
    simp only [allAt,sum4,sum3,z,Nat.add_zero]
  unfold Crossing.price unspent returned
  rw [cost_eq,deg_eq,sumI,zero,Nat.mul_zero,Nat.zero_add]
  simp only [h,occupied,realStar,Foot.Mixed.count_eq]
  rfl

theorem exact_line (i : Fin 5) (x : Window 5) :
    allAt i.succ (price realCover (kept i)) (none,x) = allAt i (cash i) x := by
  change allAt i (fun y => price realCover (kept i) (none,y)) x = _
  rw [funext (exact_price i)]

end Ternary.Active.Refine.Cascade.Crossing.Test
