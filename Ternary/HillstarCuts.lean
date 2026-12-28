import Ternary.DarterRange
import Ternary.JackdawMain

/-! Point parity and the first mixed rank price on actual letter sections. -/
namespace Ternary.Hillstar
open Lower Chart
set_option maxHeartbeats 2490000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix
variable {d : Nat} {S M : List (Box d)}

/-- Forget the discount, without changing occurrence counts at any point. -/
theorem expand (h : Mixed S M) : Double (S ++ M ++ M) := by
  intro x
  rw [Cycle.count_join,Cycle.count_join]
  have := h x
  omega

theorem add (A B : List (Box d)) (r : Nat) :
    C (A ++ B) r=C A r+C B r := by
  induction A with
  | nil => simp [C]
  | cons b A ih =>
    unfold C at *
    simp only [List.cons_append,total_cons,ih]
    omega

theorem congruence (h : Mixed S M) :
    (C S 0 + 2*C M 0 + 2*C S 1) % 4 = 2 := by
  have a := Myrtle.low_mod (expand h)
  simp only [add] at a
  omega

theorem letter {A U : List (Box (d+1))} (h : Mixed A U)
    (i : Fin (d+1)) (v : Fin 3) :
    Mixed (restrictList A i v) (restrictList U i v) := by
  have r := restrict_double (expand h) i v
  simp only [restrictList, List.filter_append, List.map_append] at r
  intro x
  have y := r x
  rw [Cycle.count_join,Cycle.count_join] at y
  unfold restrictList
  omega

/-- Restricting at one letter can turn lines, but not higher ranks, into points. -/
theorem points (A : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) :
    C (restrictList A i v) 0 ≤ C A 0+C A 1 := by
  rw [C,restrict_total,C,C,← total_plus]
  apply total_le
  intro b _
  rw [pairs_shrink b i]
  cases e : pairs (shrink b i) with
  | zero => cases axis b i <;> simp [isPair,Side.hit] <;> split <;> omega
  | succ r => simp

theorem no_single {A U : List (Box (d+1))} (h : Mixed A U) (a : C A 0=0) :
    C A 1≠1 := by
  intro b
  have z (i v) : C (restrictList A i v) 0=0 := by
    have := congruence (letter h i v)
    have := points A i v
    omega
  have c := all_axes A 0
  simp [z,sum3,a,b,sumI_zero] at c

theorem triangle (h : Mixed S M) :
    6≤3*C S 0 + 2*C S 1 + 6*C M 0 := by
  have l := congruence h
  cases d with
  | zero =>
    have z : C S 1=0 := by
      unfold C
      have e (b : Box 0) : (if pairs b=1 then 1 else 0)=0 := by
        have := pairs_le b
        simp [show pairs b ≠ 1 by omega]
      simp only [e,total_const,Nat.zero_mul]
    omega
  | succ d =>
    have t := no_single h
    omega

end Ternary.Hillstar
