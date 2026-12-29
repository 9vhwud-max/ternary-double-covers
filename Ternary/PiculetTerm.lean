import Ternary.PardaloteGeneral

/-! Signed cylinders on cut words. Each of the three modes has line sum two. -/
namespace Ternary.Piculet
open Lower Chart
set_option maxHeartbeats 3070000
set_option maxRecDepth 4096

open Greylag Rosella
variable {n : Nat} {I : Type}
/-- 0 and 1 are complementary pairs; 2 is the full signed axis. -/
abbrev Mode := Fin 3
abbrev Row (I : Type) := I → Mode

def factor (b : Mode) (v : Cut) : Int :=
  if b=2 then (if v=none then -1 else 1)
  else if b=0 then (if v=none ∨ v=some 0 then 1 else 0)
  else (if v=none ∨ v=some 0 then 0 else 1)

def total4 (f : Cut → Int) := f (some 0)+f (some 1)+f (some 2)+f none
def term (r : Row I) : Path I → Int
  | [] => 1
  | (i,u)::X => factor (r i) u * term r X

theorem values (b : Mode) (v : Cut) :
    factor b v=0 ∨ factor b v=1 ∨ factor b v= -1 := by
  rcases choices v with rfl|rfl|rfl|rfl <;> revert b <;> decide

theorem line (b : Mode) : total4 (factor b)=2 := by revert b;decide

theorem negative (b : Mode) (u : Cut) (t : factor b u= -1) :
    u=none ∧ ∀ v, factor b (some v)=1 := by
  rcases choices u with rfl|rfl|rfl|rfl <;> revert b <;> decide

theorem pair (u : Cut) : factor 0 u=0 ∨ factor 1 u=0 := by
  rcases choices u with rfl|rfl|rfl|rfl <;> decide

theorem bounded (r : Row I) (X : Path I) :
    term r X=0 ∨ term r X=1 ∨ term r X= -1 := by
  induction X with
  | nil => exact .inr (.inl rfl)
  | cons a X ih =>
    obtain ⟨i,u⟩ := a
    rcases values (r i) u with z|z|z <;> rcases ih with a|a|a <;> simp [term,z,a]

theorem permute (r : Row I) {X Y : Path I} (e : X.Perm Y) : term r X=term r Y := by
  induction e with
  | nil => rfl
  | cons x _ ih => cases x;rw [term,term,ih]
  | swap x y s => cases x;cases y;rw [term,term,term,term,Int.mul_left_comm]
  | trans _ _ u v => exact u.trans v

theorem divide (r : Row I) (X : Path I) (i : I) :
    total4 (fun u => term r ((i,u)::X))=2*term r X := by
  simp only [total4,term,←Int.add_mul]
  exact congrArg (fun z => z*term r X) (line (r i))

theorem vanishes (r : Row I) {X : Path I} {i : I} {u : Cut} (h : (i,u)∈X)
    (t : factor (r i) u=0) : term r X=0 := by
  induction X with
  | nil => contradiction
  | cons a X ih =>
    obtain ⟨j,v⟩ := a
    rcases List.mem_cons.mp h with e|m
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rw [term,t,Int.zero_mul]
    rw [term,ih m,Int.mul_zero]

end Ternary.Piculet
