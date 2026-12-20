import Ternary.FootJoint
import Ternary.FootPairs
import Ternary.FootApart

/-! Finite five-coordinate obstruction and an executable checker for an
individual proposed mask. Acceptance is necessary, not sufficient for
a counterexample. No exhaustive search of all masks is assumed here. -/
namespace Ternary.Active.Refine.Foot
open Chart Lower SupportCode
variable {d : Nat} {L : List (Box d)} {B : List (Box 5)} {J : Window 5 → Nat}

theorem pair_budget (t : Trial B J) (lo : 173 ≤ census 1 1 J) :
    8 ≤ B.length ∧ 2*subtotal J (occupied B)+3 ≤ 4*B.length*(B.length-1) :=
  constrain (t.range lo).1 t.totals.2.1 (Nat.le_trans (paid t (separates t)) (sum_cap t))

def words {α : Type} (A : List α) : (n : Nat) → List (Word α n)
  | 0 => [()]
  | n+1 => A.flatMap fun x => (words A n).map (fun y => (x,y))

theorem exhaustive {α : Type} (A : List α) (all : ∀ u, u ∈ A) (x : Word α d) : x ∈ words A d := by
  induction d with
  | zero => cases x; exact List.mem_cons_self
  | succ n ih =>
    rw [words]
    exact List.mem_flatMap.mpr ⟨x.1,all _,List.mem_map.mpr ⟨x.2,ih _,rfl⟩⟩

theorem words_length {α : Type} (A : List α) (d : Nat) :
    (words A d).length = A.length^d := by
  induction d with
  | zero => rfl
  | succ n ih =>
    rw [words,List.length_flatMap]
    refine Eq.trans ?_ ((total_const A (A.length^n)).trans (Nat.pow_succ _ _).symm)
    apply congrArg List.sum; apply congrArg (fun f : α → Nat => A.map f)
    funext x; exact Eq.trans (List.length_map _) ih

def symbols : List Cut := [none,some 0,some 1,some 2]
def sides : List Side := [.one 0,.one 1,.one 2,.omitOne 0,.omitOne 1,.omitOne 2]
def windows : List (Window 5) := words symbols 5
def types : List (Box 5) := words sides 5

theorem alphabet : windows.length = 1024 ∧ types.length = 7776 ∧
    (∀ x, x ∈ windows) ∧ ∀ b, b ∈ types := by
  refine ⟨words_length symbols 5,words_length sides 5,exhaustive symbols ?_,exhaustive sides ?_⟩
  · intro x; cases x with
    | none => exact List.mem_cons_self
    | some v => revert v; decide +kernel
  intro b; cases b with
  | one v | omitOne v => revert v; decide +kernel

def mask (E : Window 5 → Bool) (x : Window 5) : Nat := (E x).toNat

def checkLine (B : List (Box 5)) (J : Window 5 → Nat) (x : Window 5) (j : Fin 5) : Bool :=
  (symbols.all fun u => decide (J (put x j u) = 1)) && decide (allAt j (count B) x = 6)

def checkCell (B : List (Box 5)) (J : Window 5 → Nat) (x : Window 5) : Bool :=
  if J x = 1 then
    decide (count B x = 0 ∨ count B x = 2) && (List.finRange 5).any (checkLine B J x)
  else true

def screen (B : List (Box 5)) (E : Window 5 → Bool) : Bool :=
  let J := mask E
  let n := census 1 1 J
  let p := subtotal J (occupied B)
  decide (8 ≤ B.length ∧ B.length ≤ 135 ∧ 173 ≤ n ∧ n ≤ 1023) &&
    decide (2*p+3 ≤ 4*B.length*(B.length-1) ∧ 256*B.length+78 ≤ 68*p) &&
    decide (n = subtotal J (count B)+1) &&
    windows.all (checkCell B J) &&
    (B.all fun b => decide (6 ≤ area J b ∧ area J b ≤ 32)) &&
    (B.any fun b => decide (11 ≤ area J b))

theorem screen_iff (B : List (Box 5)) (E : Window 5 → Bool) :
    screen B E = true ↔ Trial B (mask E) ∧ 173 ≤ census 1 1 (mask E) := by
  let J := mask E
  have cell : windows.all (checkCell B J) = true ↔
      ∀ x, J x = 1 → (count B x = 0 ∨ count B x = 2) ∧ ∃ j, Triangle B J x j := by
    have line (x j) : checkLine B J x j = true ↔ Triangle B J x j := by
      simp only [checkLine,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Triangle]
      have all (x) : x ∈ symbols := by
        cases x with
        | none => exact List.mem_cons_self
        | some v => revert v; decide +kernel
      simp only [all,forall_const]
    rw [List.all_eq_true]
    constructor
    · intro h x k
      have a := h x (alphabet.2.2.1 x)
      simp only [checkCell,k,ite_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,
        List.mem_finRange,true_and,line] at a
      exact a
    intro h x _
    by_cases k : J x = 1
    · simp only [checkCell,k,ite_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,
        List.mem_finRange,true_and,line]; exact h x k
    simp [checkCell,k]
  have bin (x) : J x ≤ 1 := by unfold J mask; cases E x <;> decide
  change windows.all (checkCell B (mask E)) = true ↔ _ at cell
  simp only [screen,Bool.and_eq_true,decide_eq_true_eq,cell,List.any_eq_true,
    List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨_,up,lo,_⟩,_,pr⟩,u⟩,c⟩,f⟩,e⟩
    have m : 2*subtotal J (occupied B) = subtotal J (count B) := by
      unfold subtotal; rw [←census_mul]
      apply congrArg (census 1 1); funext x
      by_cases z : J x = 0
      · simp [z]
      rcases (c x (by have := bin x; omega)).1 with a|a <;> simp [occupied,a] <;> omega
    exact ⟨⟨bin,u,fun x k => (c x k).1,fun x k => (c x k).2,up,f,e,
      by unfold J at m; omega⟩,lo⟩
  rintro ⟨t,lo⟩
  have p := pair_budget t lo
  exact ⟨⟨⟨⟨⟨⟨p.1,t.total,lo,t.totals.2.2.2⟩,p.2,(t.range lo).2.2.2⟩,t.unit⟩,
    fun x k => ⟨t.mass x k,t.triangles x k⟩⟩,t.footprints⟩,t.dense⟩

theorem search_five (h : Double L) (w : Five L) (small : L.length < 2^d) :
    ∃ B E, B.Nodup ∧ (∀ b ∈ B, b ∈ types) ∧ 8 ≤ B.length ∧ B.length ≤ 135 ∧
      screen B E = true := by
  obtain ⟨B,J,t,q,lo,_,_,_,_,_⟩ := finite_five h w small
  let E (x) := decide (J x = 1)
  have e : mask E = J := by
    funext x
    by_cases k : J x = 1
    · simp [mask,E,k]
    simp [mask,E,show J x = 0 by have := t.binary x; omega]
  refine ⟨B,E,q,fun b _ => alphabet.2.2.2 b,(pair_budget t lo).1,t.total,?_⟩
  rw [screen_iff,e]; exact ⟨t,lo⟩

theorem by_exclusion (h : Double L) (w : Five L)
    (clear : ∀ B E, B.Nodup → 8 ≤ B.length → B.length ≤ 135 → screen B E = false) :
    2^d ≤ L.length := by
  apply Nat.le_of_not_lt; intro small
  obtain ⟨B,E,q,_,lo,hi,b⟩ := search_five h w small
  rw [clear B E q lo hi] at b
  contradiction

end Ternary.Active.Refine.Foot
