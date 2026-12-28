import Ternary.RollerTurn

/-! The star budget and the exact three-letter counts. -/
namespace Ternary.Roller
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Oilbird
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {C W : List (Sheet j)} {E R : List (Sheet (j+1))} {k : Nat}

def count (E : List (Sheet (j+1))) (v : Fin 3) := (cutSheets (some v) E).length

theorem child_le (E : List (Sheet (j+1))) (u : Cut) :
    (cutSheets u E).length ≤ E.length := by
  induction E with
  | nil => exact Nat.le_refl _
  | cons e E ih => rw [cutSheets];split <;> (try simp only [List.length_cons]) <;> omega

theorem misses {e : Sheet (j+1)} (he : e∈E) {u : Cut} (ha : admits u e.1≠1) :
    (cutSheets u E).length < E.length := by
  induction E with
  | nil => cases he
  | cons f E ih =>
    rw [cutSheets,List.length_cons]
    rcases List.mem_cons.mp he with rfl|t
    · rw [ite_eq_right ha];have := child_le E u;omega
    have := ih t
    split <;> (try simp only [List.length_cons]) <;> omega

theorem open_sum (h : Simple E) :
    (cutSheets none E).length + openCount E=E.length := by
  unfold openCount
  induction E with
  | nil => rfl
  | cons e E ih =>
    have hi := ih (fun _ w => h _ (List.mem_cons_of_mem _ w))
    rcases (h e List.mem_cons_self).1 with he|⟨a,he⟩
    · simp [cutSheets,he,extra,admits];omega
    have hx : shows none (Side.one a)=1 := (by decide : ∀ x, shows none (Side.one x)=1) a
    simp only [cutSheets,he,extra,admits,hx,reduceCtorEq,ite_false,ite_true,total_cons,List.length_cons]
    omega

theorem letters_sum (h : Simple E) :
    count E 0+count E 1+count E 2=E.length+2*openCount E := by
  have := open_sum h
  have := sheet_total E
  unfold count
  simp only [Greylag.four,openCount] at *
  omega

theorem newly_size (E : List (Sheet (j+1))) : (newly E).length=openCount E := by
  unfold openCount
  induction E with
  | nil => rfl
  | cons e E ih =>
    by_cases t : e.1=none <;> simp [extra,newly,ih,t,Nat.add_comm]

theorem star_length (E : List (Sheet (j+1))) (h : Simple R) :
    (incoming none E R).length+openCount R=R.length+openCount E := by
  have := open_sum h
  simp only [incoming,Flycatcher.child,ite_true,List.length_append,newly_size]
  omega

end Ternary.Roller
