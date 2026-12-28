import Ternary.RosefinchCensus

/-! Only the exact-budget groups have to be panels. -/
namespace Ternary.Rosefinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {b c : Box j} {r t : Box (j+1)}

def ReadyGroup (L : List (Box j)) :=
  CometCore.weight L ≤ 2^j*L.length ∧
    (2^j*L.length ≤ CometCore.weight L → Panel L)

theorem at_point (g : Even L) (x : Point j) : tally L x%2=0 := by
  induction j with
  | zero =>
    have a : tally L x = total L (vol ()) := rfl
    rw [a];exact g ()
  | succ j ih =>
    obtain ⟨v,y⟩ := x
    rw [←project_tally]
    exact ih (even_crop g (some v)) y

theorem all_twice (h : DawnMix.Mixed A.flatten M) (g : Solid A) (m : L∈A) :
    Twice L := by
  intro x
  have e : tally A.flatten x=total A (fun C => tally C x) := by
    clear h g m
    induction A with
    | nil => rfl
    | cons C A ih => rw [List.flatten_cons,total_cons,←ih];simp [tally]
  have k := h x
  rw [e] at k
  have := top (fun C => tally C x) m
  have p : tally L x%2=0 := by
    exact at_point (g L m) x
  omega

theorem close_total {α : Type} (S : List α) (f g : α → Nat)
    (a : ∀ x∈S, f x≤g x) (k : total S g≤total S f) :
    ∀ x∈S, g x≤f x := by
  induction S with
  | nil => intro x h;cases h
  | cons y S ih =>
    have u := a y List.mem_cons_self
    have v (x) (m : x∈S) := a x (List.mem_cons_of_mem _ m)
    have := total_le S f g v
    rw [total_cons,total_cons] at k
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · omega
    exact ih v (by omega) x m

theorem strict (h : DawnMix.Mixed A.flatten M) (g : Solid A)
    (e : ∀ L∈A, ReadyGroup L) (x : A.flatten≠[]) :
    2^j+1 ≤ A.flatten.length+M.length := by
  have q := full_count _ (all_paid h g)
  rw [mass_count] at q
  let f := fun L : List (Box j) => 2^j*L.length
  have d : total A f=2^j*A.flatten.length := by
    rw [flatten_count,←total_scale]
  have a (C) (m : C∈A) : CometCore.weight C≤f C := (e C m).1
  have u := total_le A _ _ a
  apply Nat.le_of_not_gt
  intro k
  have s := Nat.mul_le_mul_left (2^j) (show A.flatten.length+M.length≤2^j by omega)
  rw [Nat.mul_add] at s
  have b := close_total A _ _ a (by omega)
  have t := no_extra _ (all_paid h g) (by rw [mass_count];omega)
  obtain ⟨C,m,p⟩ := underweight t (fun C m => (e C m).2 (b C m)) (fun _ m => all_twice h g m) x
  exact Nat.not_le.mpr p (b C m)

end Ternary.Rosefinch
