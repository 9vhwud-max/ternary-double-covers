import Ternary.AuroraDensePair

/-! The visible singleton colours prescribe all three invisible odd traces
modulo two. There is no sink or component condition in this calculation. -/
namespace Ternary.AuroraDense
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Chart Lower SupportCode Surge
open scoped Classical
variable {n d : Nat}

variable {L : List (Box (n+1))}

def bin (L : List (Box (n+1))) (i : Fin (n+1)) (s : Side) : List (Box n) :=
  (L.filter (fun b => decide (axis b i = s))).map (fun b => shrink b i)

def hidden (L : List (Box (n+1))) (i : Fin (n+1)) (y : Window n) :=
  sum3 fun a => count (bin L i (.omitOne a)) y

def light (L : List (Box (n+1))) (i : Fin (n+1)) (y : Window n) :=
  total (oddSlice L i none) (vol y)

def bit (L : List (Box (n+1))) (i : Fin (n+1)) (y : Window n) :=
  if light L i y % 4 = 0 then 1 else 0

def prescribed (L : List (Box (n+1))) (i : Fin (n+1)) (a : Fin 3) (y : Window n) :=
  (count (bin L i (.one a)) y + bit L i y) % 2

private theorem parity_list (A : List (Box n)) (y : Window n) :
    count A y % 2 = total A (vol y) % 2 := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    change (oddHit y b + count A y) % 2 = (vol y b + total A (vol y)) % 2
    unfold oddHit;omega

theorem trace_total (L : List (Box (n+1))) (i : Fin (n+1)) (y : Window n) :
    light L i y + 2*sum3 (fun a => total (bin L i (.omitOne a)) (vol y)) =
    total L (vol (extendAt y i none)) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    have s : ∀ a, overlap none (.one a) = 1 := by decide
    have p : ∀ a, overlap none (.omitOne a) = 2 := by decide
    unfold light oddSlice bin at ih ⊢
    rw [total_cons,oddSlice_vol]
    cases h : axis b i with
    | one a => simp only [sum3] at ih; simp [s,h,sum3,total_cons] <;> omega
    | omitOne a =>
      rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;>
        simp [sum3,h,p,total_cons] at ih ⊢ <;> omega

theorem hidden_bit (h : Double L) (i : Fin (n+1)) (y : Window n) :
    hidden L i y % 2 = bit L i y := by
  have t := double_mod h (extendAt y i none)
  rw [←trace_total] at t
  have e (a) := parity_list (bin L i (.omitOne a)) y
  have := e 0;have := e 1;have := e 2
  unfold hidden bit
  simp only [sum3] at t ⊢
  split <;> omega

theorem colour (L : List (Box (n+1))) (i : Fin (n+1)) (a : Fin 3) (y : Window n) :
    count (bin L i (.one a)) y + hidden L i y =
      count (restrictList L i a) y + count (bin L i (.omitOne a)) y := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    unfold hidden bin restrictList count at ih ⊢
    cases h : axis b i with
    | one v =>
      by_cases e : v=a <;> simp [sum3,h,Side.hit,e,Ne.symm,total_cons] at ih ⊢ <;> omega
    | omitOne v =>
      rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;>
        rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;>
        simp [sum3,h,Side.hit,total_cons] at ih ⊢ <;> omega

theorem invisible (h : Double L) (i : Fin (n+1)) (a : Fin 3) (y : Window n) :
    count (bin L i (.omitOne a)) y % 2 = prescribed L i a y := by
  have p : count (restrictList L i a) y % 4 + 2*carry (restrictList L i a) y = 2 :=
    carry_formula (restrict_double h i a) y
  have := colour L i a y
  have := hidden_bit h i y
  unfold prescribed;omega

end Ternary.AuroraDense
