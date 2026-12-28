import Ternary.RosefinchTile

/-! Rigidity of a mixed cover with no parity mass to spare. -/
namespace Ternary.Rosefinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {b c : Box j} {r t : Box (j+1)}

theorem all_paid (h : DawnMix.Mixed A.flatten M) (g : Solid A)
    (w : Window j) : 1≤points A M w := by
  by_cases e : ∃ C∈A, bit C w≠0
  · obtain ⟨C,m,p⟩ := e
    have := top (fun L => bit L w) m
    unfold points;omega
  have k := mixed_charge h w
  rw [flatten_bit g (fun C hc => Classical.byContradiction (fun q => e ⟨C,hc,q⟩))] at k
  unfold points;omega

theorem full_count (f : Window j → Nat) (h : ∀ w, 1≤f w) :
    2^j*2^j≤census 1 1 f := by
  have e:=census_mono 1 1 (f:=fun _ => 1) h
  rw [census_const,Nat.one_mul] at e
  rw [←Nat.mul_pow]
  exact e

theorem no_extra (f : Window j → Nat) (h : ∀ w, 1≤f w)
    (s : census 1 1 f≤2^j*2^j) (w : Window j) : f w=1 := by
  induction j with
  | zero =>
    cases w
    change f ()≤1 at s
    exact Nat.le_antisymm s (h ())
  | succ j ih =>
    have t (u : Cut) := full_count (fun x => f (u,x)) (fun x => h (u,x))
    have q := t none;have := t (some 0);have := t (some 1);have := t (some 2)
    rw [census,Nat.pow_succ,show 2^j*2*(2^j*2)=2^j*2^j*4 from by
      rw [show (4:Nat)=2*2 from rfl];ac_rfl] at s
    simp only [Nat.one_mul,census_add] at s
    obtain ⟨u,w⟩ := w
    refine ih (fun x => f (u,x)) (fun x => h (u,x)) ?_ w
    have e : u=none ∨ u=some 0 ∨ u=some 1 ∨ u=some 2 := by
      cases u with
      | none => exact .inl rfl
      | some x =>
        rcases show x=0 ∨ x=1 ∨ x=2 by omega with rfl|rfl|rfl <;> simp
    rcases e with rfl|rfl|rfl|rfl <;> omega

theorem panel_mass (A : List (List (Box j))) :
    census 1 1 (fun w => total A (fun L => bit L w))=total A CometCore.weight := by
  induction A with
  | nil =>
    change census 1 1 (d:=j) (fun _ => 0)=0
    rw [census_const,Nat.zero_mul]
  | cons C A ih =>
    simp only [total_cons,census_add,ih]
    rfl

theorem mass_count (A : List (List (Box j))) (M : List (Box j)) :
    census 1 1 (points A M)=total A CometCore.weight+2^j*M.length := by
  unfold points
  rw [census_add,panel_mass,census_total]
  simp only [mark,unit_marks,total_const]

end Ternary.Rosefinch
