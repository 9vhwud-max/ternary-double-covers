import Ternary.WeakExData
import Ternary.Lift

namespace Ternary.Active.Refine.Foot.Offset.WeakEx
open Chart Lower Cascade SupportCode OuterPay Cycle
attribute [local instance] Mixed.eachCut
variable {d : Nat} {L : List (Box d)} {i j : Fin 4} {x : Window 4}

def Face (L : List (Box d)) (F : Window 4 → Window d) (I : Fin 4 → Fin d) :=
  (∀ x i v, put (F x) (I i) v = F (put x i v)) ∧
  ∀ i x, flag i x = 1 →
    serves L (I i) (F x) ∧ count L (F x) = pop x ∧ crowd L (F x) = deg x

variable {F : Window 4 → Window d} {I : Fin 4 → Fin d}

theorem fixed (p : flag i x = 1) (v : Cut) : flag i (put x i v) = 1 := by
  rw [←flags,field_self,flags,p]

theorem tested (s : Face L F I) (a : need i x) :
    Weak L (I i) (F (put x i none)) := by
  have q (v) := s.2 i _ (fixed a.1 v)
  have z := (q none).2.1.trans (rays _ _ a.1).2.2
  refine ⟨(q none).1,z,?_⟩
  have t (v) : send L (I i) (F (put x i v)) =
      if pop (put x i v) = 0 then 0 else base (deg (put x i v)) := by
    have p := (rays _ _ (fixed a.1 v)).1
    have e : vote L (F (put x i v)) (I i) = 1 := ite_eq_left (q v).1
    simp only [send,surplusMark,(q v).2.1,(q v).2.2,e,Nat.sub_eq_zero_of_le p,
      Nat.mul_zero,Nat.add_zero,Nat.mul_one]
  have p : ask L (I i) (F (put x i none)) = 258 := by
    have e : vote L (F (put x i none)) (I i) = 1 := ite_eq_left (q none).1
    simp [ask,z,(q none).2.2,a.2.1,e]
  simp only [allAt,s.1,put_twice,t]
  apply Nat.lt_of_lt_of_le a.2.2
  simp only [sum4,p]
  exact Nat.le_add_right _ _

theorem reach (s : Face L F I) (m : hot x ≠ 0) :
    weakSet L (F x) ≠ 0 := by
  obtain ⟨f,q⟩ := routes x m
  let y := put x (via x) (letter x)
  have p := tested s q
  apply OuterPay.witness.mpr
  refine ⟨_,_,p,?_⟩
  have a := Walk.step Walk.here p.1 (axis y (issue x))
  change Walk L _ (put (F (put y (issue x) none)) (I (issue x)) (axis y (issue x))) at a
  rw [s.1,put_twice,put_back] at a
  have u := Walk.step a (s.2 _ _ (fixed f (letter x))).1 (axis x (via x))
  simp only [s.1,y,put_twice,put_back] at u
  exact u

theorem weak_bound (s : Face L F I) (x : Window 4) :
    hot x ≤ weakSet L (F x) := by
  by_cases e : hot x = 0
  · omega
  have := reach s e; unfold hot at *; split <;> omega

def block : List (Box 4) := wide 4 ++ masks 4 ++ masks 4

theorem double : Double block := by
  intro x
  rw [block,count_join,count_join]
  have := certificate x; omega

theorem size : block.length = 26 := by decide +kernel

theorem cap : Five block := by
  intro i
  have q (j) : component block i j ≤ 1 := by unfold component; split <;> decide
  exact Nat.le_trans (sumI_mono q) (by decide)

theorem measure (x : Window 4) : count block x = pop x + 2*copies x := by
  have h : count block x = count (wide 4) x + count (masks 4) x + count (masks 4) x := by
    simp [block,count,total,Nat.add_assoc]
  rw [h,(matrix x).1,(matrix x).2];omega

theorem odd (i : Fin 4) (x : Window 4) : field block i x % 2 = flag i x := by
  have h : field block i x = field (wide 4) i x + field (masks 4) i x +
      field (masks 4) i x := by simp [block,field,total,Nat.add_assoc]
  rw [h,←flags]; omega

theorem arrows (n : i ≠ j) : changes block i j := by
  obtain ⟨a,b⟩ := cross i j n
  exact ⟨center i j,none,by rw [odd,a],by rw [odd,odd]; exact b⟩

theorem full : Face block id id := by
  have p (i) (x) (u : flag i x = 1) : serves block i x := by
    refine ⟨⟨by rw [odd,u],fun j _ => ?_⟩,none,?_⟩
    · by_cases n : i = j
      · rw [n]; exact Nat.le_refl _
      exact ordered _ _ (arrows n)
    rw [measure,(rays _ _ u).2.2,(rays _ _ (fixed u none)).2.1]
  refine ⟨fun _ _ _ => rfl,fun i x h => ⟨p i x h,?_,?_⟩⟩
  · simp [measure,(rays _ _ h).2.1]
  apply congrArg sumI
  funext j
  by_cases e : flag j x = 1
  · rw [e]; exact ite_eq_left (p j x e)
  have k : ¬ serves block j x := fun s => e ((odd j x).symm.trans s.1.1)
  have z := odd j x
  exact (show vote block x j = 0 from ite_eq_right k).trans (by omega)

theorem precise (x : Window 4) : weakSet block x = hot x := by
  have := weak_bound full x
  change hot x ≤ weakSet block x at this
  have b : weakSet block x ≤ 1 := Nat.sub_le _ _
  unfold hot at *
  split
  · rename_i k
    apply Classical.byContradiction; intro q
    obtain ⟨i,y,w,a⟩ := OuterPay.witness.mp q
    obtain ⟨j,s⟩ : ∃ j, serves block j x := by
      cases a with
      | here => exact ⟨_,w.1⟩
      | step _ t v => exact ⟨_,keep t v⟩
    have p : flag j x = 1 := (odd j x).symm.trans s.1.1
    have z : flag j x ≤ deg x := sumI_ge (fun i => flag i x) j
    omega
  rename_i p
  rw [ite_eq_right p] at this
  omega

theorem counter :
    Double block ∧ Five block ∧ block.length = 26 ∧ census 1 1 (weakSet block) = 120 ∧
      4851 * 4^4 < 10691 * census 1 1 (weakSet block) := by
  rw [funext precise,totals.1]
  exact ⟨double,cap,size,rfl,by decide⟩

end Ternary.Active.Refine.Foot.Offset.WeakEx
