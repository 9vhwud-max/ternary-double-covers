import Ternary.ThornGather

/-! All cheap four-faces, classified relative to the marked pair of directions. -/
namespace Ternary.Thorn
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


/-- The shared three-face, seen from the two possible types of axis. -/
def Jlink (x : Band) :=
  6 ≤ x.l.z+x.r.z ∧ 6 ≤ x.l.h+x.r.h
def Rlink (x : Mat) :=
  3 ≤ x.b.z+x.d.z ∧ 4 ≤ x.a.t+x.c.t ∧ 4 ≤ x.b.t+x.d.t
def Jcheap (x : Band) := 7 ≤ x.r.z ∧ 5 ≤ x.l.h ∧ 5 ≤ x.r.h ∧ x.l.o = 0

def check22 (a : P4) : Bool :=
  let x := band a
  let y := tri a
  (thin.contains x && cheap.contains x.grade) &&
  (!(decide (6 ≤ x.l.z+x.r.z) && decide (6 ≤ x.l.h+x.r.h)) ||
    (jShelf.contains x.id && decide (7 ≤ x.r.z ∧ 5 ≤ x.l.h ∧ 5 ≤ x.r.h ∧ x.l.o = 0))) &&
  (!(decide (3 ≤ y.b.z+y.d.z) && decide (4 ≤ y.a.t+y.c.t) && decide (4 ≤ y.b.t+y.d.t)) ||
    (rShelf.contains y.id && tags.contains (y.id,y.weight,y.a.o)))

theorem check_all : Aster.tables.all check22=true := by decide +kernel

structure Small (a : P4) : Prop where
  low : band a ∈ thin
  cost : (band a).grade ∈ cheap
  spec : Jlink (band a) → Jcheap (band a)
  j : Jlink (band a) → (band a).id ∈ jShelf
  r : Rlink (tri a) → (tri a).id ∈ rShelf ∧
    ((tri a).id,(tri a).weight,(tri a).a.o) ∈ tags

theorem small22 {L : List (Box 4)} (h : Double L) (e : L.length=22) :
    Small (table L) := by
  have w := List.all_eq_true.mp check_all _ (Aster.upper h e)
  simp only [check22,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    List.contains_iff_mem,decide_eq_true_eq] at w
  have j (t : Jlink (band (table L))) :=
    w.1.2.resolve_left (fun he => he (by simpa only [Bool.and_eq_true,decide_eq_true_eq,Jlink] using t))
  refine ⟨w.1.1.1,w.1.1.2,fun t => (j t).2,fun t => (j t).1,fun t => ?_⟩
  exact w.2.resolve_left (fun he => he (by simpa only [Bool.and_eq_true,decide_eq_true_eq,Rlink,and_assoc] using t))

structure Minimum (a : P4) : Prop where
  low : band a ∈ thin
  cost : (band a).grade = optimum
  j : Jlink (band a) → (band a).id=jGoal ∧ Jcheap (band a)
  r : Rlink (tri a) → (tri a).id=rGoal ∧ (tri a).b.z=9

theorem small21 {L : List (Box 4)} (h : Double L) (e : L.length=21) :
    Minimum (table L) := by
  have u := optimal_four_support h e
  rw [← table_prof] at u
  rcases u with g|g|g|g <;> rw [g] <;> constructor
  all_goals first | rfl | decide +kernel | (simp [Jlink,Jcheap,Rlink,band,tri,
    pack3,pack2,c30,c31,c32,c33,c20,c21,c22,Mat.id,Col.id,Band.id,rGoal,jGoal])

end Ternary.Thorn
