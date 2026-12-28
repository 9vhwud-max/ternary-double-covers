import Ternary.BluethroatExact

/-! An integral saving at every node of a four-way decision tree. -/
namespace Ternary.Railbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear

abbrev Signal (d : Nat) := Window d → Nat

def cut (f : Signal (d+1)) (u : Cut) : Signal d := f ∘ fun w => (u,w)

theorem cut_def (f : Signal (d+1)) (u : Cut) : cut f u = fun w => f (u,w) := rfl

/-- Saving, as opposed to cost. A cut price is always rounded down. -/
def save : {d : Nat} → Signal d → Nat
  | 0, f => f () % 2
  | _+1, f => Greylag.four (fun u => save (cut f u))/2

def pulse (f : Signal (d+1)) := Greylag.four (fun u => save (cut f u))%2

theorem split_save (f : Signal (d+1)) :
    Greylag.four (fun u => save (cut f u))=2*save f+pulse f := by
  rw [save,pulse];omega

theorem blank (d : Nat) : save (d:=d) (fun _ => 0)=0 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [save];simp [cut_def,Greylag.four,ih]

theorem mass (f : Signal d) : 2^d * save f ≤ census 1 1 f := by
  induction d with
  | zero =>
    change 1*(f ()%2)≤f ()
    rw [Nat.one_mul];exact Nat.mod_le _ _
  | succ d ih =>
    have u := four_mono (fun v => ih (cut f v))
    have k : Greylag.four (fun v => 2^d*save (cut f v)) =
        2^d*Greylag.four (fun v => save (cut f v)) := by
      simp only [Greylag.four,Nat.mul_add]
    rw [k,split_save,Nat.mul_add,←Nat.mul_assoc,←Nat.pow_succ] at u
    refine Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans u ?_)
    simp only [census,Nat.one_mul,census_add,Greylag.four,cut_def]
    exact Nat.le_of_eq (by ac_rfl)

end Ternary.Railbird
