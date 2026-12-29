import Ternary.GreenletOld

/-! Pointwise comparison, with a bound on total target deposits. -/
namespace Ternary.Greenlet
open Lower Chart
set_option maxHeartbeats 4030000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
theorem twice (L : List (Box d)) (f : Box d → Box d → Nat) :
    duos L (fun a b => 2*f a b)=2*duos L f := by
  induction L with
  | nil => rfl
  | cons a A ih =>
    rw [duos,duos,total_scale,ih,Nat.mul_add]

theorem old_bound (h : CometCore.Twice L) (x : Window d) : due L x≤2*Gyrfalcon.cost L x := by
  change duos L _ ≤ 2*duos L (Berrypecker.paid L x)
  rw [← twice]
  exact duo_le (fun _ u _ v => dominated h u v x)

theorem any (h : CometCore.Twice L) (x : Window d) : due L x≤2*duos L (lit x) :=
  Nat.le_trans (old_bound h x) (Nat.mul_le_mul_left 2 (Berrypecker.any L x))

theorem at_three (h : CometCore.Twice L) (m : Thin L x) : due L x=0 := by
  have := Berrypecker.at_three m
  have := old_bound h x
  omega

theorem at_five (h : CometCore.Twice L) (m : Five L x) : due L x≤2 := by
  have := Berrypecker.at_five h m
  have := old_bound h x
  omega

theorem deposit (h : CometCore.Twice L) (u : a∈L) (v : b∈L) :
    2*census 1 1 (ind (Target L a b)) ≤ census 1 1 (fun x => fee L x a b) := by
  let E (x) := fee L x a b=2
  let B (x) := fee L x a b=1
  have w (x) : fee L x a b = 2*ind E x+ind B x := by
    have := cap L x a b
    unfold ind E B
    split <;> split <;> omega
  rw [funext w,census_add,census_mul]
  apply Indigochick.price h u v
  · intro z k
    exact Classical.byContradiction fun t => k (by simp [E,fee,t])
  · intro z p
    by_cases t : Ready L a b z
    · exact t
    unfold B fee at p
    split at p
    · split at p
      · simp at p
      contradiction
    contradiction
  intro z a b m
  unfold E fee at a
  unfold B fee at b
  simp only [m,ite_true] at a b
  split at a <;> rename_i s
  · rw [ite_eq_left s] at b
    split at a <;> grind
  contradiction

end Ternary.Greenlet
