import Ternary.PetrelLimit

/-! Even one spare unit across eighteen cuts forces the centre to have a positive pair. -/
namespace Ternary.Dipper
open Lower Chart
set_option maxHeartbeats 370000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding gap
open Myrtle hiding premium
open Hazel Ibis Harrier Petrel

variable {A : List (Box 6)} {B : List (Box 5)} {s r i j k l : Fin 6} {o : Fin 6 → Z}
variable {v w : Z}

/-- Low ranks only. Rank four is needed for the old depth-21 bill, not the matching geometry. -/
structure Peak (A : List (Box 6)) (s : Fin 6) (o : Fin 6 → Z) : Prop extends Hub A s o where
  c : C A 2=11
  t : C A 3=20

theorem Peak.five (H : Peak A s o) (D : Distinct i j k) (q : 0<count A i j k) :
    Five A i j k :=
  Wagtail.six_equal H.double H.noPoints H.lines H.c H.t i j k D q

theorem Peak.sums (H : Peak A s o) (E : C A 4=18) :
    sumCuts premium A=509 ∧ sumCuts gap A=1 ∧ sumCuts (fun B => C B 2) A=164 := by
  have g := Skylark.joint_weight H.double
  have e : sumCuts gap A+828=sumCuts Skylark.weight A := by
    have x : sumCuts (fun B => gap B+46) A=sumCuts Skylark.weight A := by
      unfold sumCuts; apply congrArg sumI; funext i
      apply congrArg sum3; funext v
      exact gap_eq (restrict_double H.double i v)
    rw [cut_add,const_sum] at x
    exact x
  have q := (rates H.double).2
  have a : sumCuts (fun B => C B 2) A=4*C A 2+6*C A 3 := all_axes A 2
  rw [H.noPoints,H.lines,H.c,H.t,E] at g q
  rw [H.c,H.t] at a; omega

theorem Peak.centre (H : Peak A s o) (v : Z) :
    C (restrictList A s v) 0=2 := by
  have p (x : Z) : C (restrictList A s x) 0≤2 := by
    have t := one_cut A s x
    have := low_mod (restrict_double H.double s x)
    rw [H.noPoints,H.center] at t; omega
  obtain ⟨x,y,h,t,e⟩ := other v
  have q := source_sum A s
  rw [H.noPoints,H.center,perm3 _ h t e] at q
  simp only [src] at q
  have := p x; have := p y; have := p v
  omega

theorem Peak.spoke_pos (H : Peak A s o) (E : C A 4=18) : 0<spoke A s := by
  apply Classical.byContradiction; intro z
  have g := line_total A s
  rw [H.center,H.lines] at g
  have q (v : Z) : 26≤premium (restrictList A s v) := by
    have l : C (restrictList A s v) 1 ≤ lineSum A (fun B => C B 1) s :=
      sum3ge (fun t => C (restrictList A s t) 1) v
    have := (paid (restrict_double H.double s v) (H.centre v)).1 (by omega)
    unfold premium; omega
  have r (i : Fin 6) : 87≤lineSum A premium i+9*(if i=s then 1 else 0) := by
    by_cases p : i=s
    · subst i; rw [ite_eq_left rfl]
      have := q 0; have := q 1; have := q 2
      simp only [lineSum,sum3]; omega
    have := (blank_row H.double H.noPoints (H.rest i p)).2
    omega
  have t := sumI_mono r
  rw [Wagtail.p_one,sumI_add,sumI_mul,sumI_delta] at t
  have u : sumI (lineSum A premium)=509 := (H.sums E).1
  omega

end Ternary.Dipper
