import Ternary.RailbirdSpill

/-! Total savings, isolated pulses and the repayment of the individual group units. -/
namespace Ternary.Railbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear

variable {α : Type}

def isolated (S : List α) : {d : Nat} → (α → Signal d) → Prop
  | 0, _ => True
  | _+1, f => hits S f≤1 ∧ ∀ u, isolated S (lower f u)

theorem no_spill (S : List α) (f : α → Signal d) :
    isolated S f → spill S f=0 := by
  induction d with
  | zero => simp [isolated,spill]
  | succ d ih =>
    rw [spill,isolated]
    rintro ⟨k,r⟩
    have p (u) := ih _ (r u)
    simp only [Greylag.four,p]
    omega

theorem pooled {V : List (List (Box d))} (h : Mixed V.flatten M) (e : Solid V) :
    2^d≤base V bit+M.length+spill V bit := by
  have f := completion h
  have b : bit V.flatten=together V bit := funext (flatten_high e)
  rw [b] at f
  have := together_price V bit
  omega

theorem refund {V : List (List (Box d))} (e : Solid V) (t : ∀ C∈V, Twice C)
    (s : ∀ C∈V, Bluethroat.Admissible C) :
    groups V+base V bit≤V.flatten.length := by
  induction V with
  | nil => simp [groups,base,total]
  | cons C V ih =>
    have g := ih (fun D m => e D (List.mem_cons_of_mem _ m))
      (fun D m => t D (List.mem_cons_of_mem _ m))
      (fun D m => s D (List.mem_cons_of_mem _ m))
    have f := personal (e C List.mem_cons_self) (t C List.mem_cons_self)
      (s C List.mem_cons_self)
    simp only [groups,base,total_cons,List.flatten_cons,List.length_append] at g ⊢
    omega

end Ternary.Railbird
