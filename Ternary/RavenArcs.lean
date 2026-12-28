import Ternary.RavenSquare

/-! An agreeing pair of rows blocks a submatrix of possible arcs. -/
namespace Ternary.Raven
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}

noncomputable def arcs (A : List (Box d)) :=
  sumI (fun i => sumI (flag A i))

theorem all_possible (p : Panel A) (m : a∈A) (i j : Fin d) :
    flag A i j≤off (slots a) i j := by
  by_cases h : broad A i j
  · have k : j≠i := by rintro rfl;exact never_loop _ _ h
    simp [flag,off,h,k,slots,source_pair p m h,target_pair p m h]
  simp [flag,h]

theorem arc_bound (p : Panel A) (m : a∈A) :
    arcs A+pairs a≤pairs a*pairs a := by
  have e : arcs A≤square (slots a) :=
    sumI_mono (fun i => sumI_mono (all_possible p m i))
  have := slot_sq a;omega

theorem short_zero (n : A.length<6) : arcs A=0 := by
  have g (i j : Fin d) : flag A i j=0 :=
    ite_eq_right (fun t => Nat.not_lt_of_le (length_six t) n)
  simp only [arcs,show flag A=(fun _ _ => 0) from funext (fun i => funext (g i)),sumI_zero]

theorem missing_pair (p : Panel (a::A)) (n : (a::A).length=6) (m : b∈A) (i j : Fin d) :
    flag (a::A) i j + off (coincide a b) i j≤off (slots a) i j := by
  have q := all_possible p List.mem_cons_self i j
  by_cases e : broad (a::A) i j
  · have r : axis a i≠axis b i ∨ axis a j≠axis b j := by
      by_cases u : axis a i=axis b i
      · exact .inr (fun v => six_block p n m u v e)
      exact .inl u
    have z : off (coincide a b) i j=0 := by
      rcases r with t|t <;> simp [off,coincide,t]
    rw [z,Nat.add_zero];exact q
  rw [flag,ite_eq_right e,Nat.zero_add]
  unfold off;split
  · exact Nat.le_refl _
  exact Nat.mul_le_mul (coincide_le a b i) (coincide_le a b j)

theorem omit_coincide (p : Panel (a::A)) (n : (a::A).length=6) (m : b∈A) :
    arcs (a::A)+square (coincide a b)≤square (slots a) := by
  have y := sumI_mono (fun i => sumI_mono (missing_pair p n m i))
  simp only [sumI_add] at y
  exact y

end Ternary.Raven
