import Ternary.HamerkopStall

/-! A partial word of cuts and its ordinary witnesses. -/
namespace Ternary.Rosella
open Lower Chart
set_option maxHeartbeats 2750000
set_option maxRecDepth 4096

open Greylag
open scoped Classical
variable {I : Type} {B : (I → Side) → Prop} {i j k l : I}
  {X : List (I × Cut)} {u v : Cut}

abbrev Pool (I : Type) := (I → Side) → Prop
abbrev Path (I : Type) := List (I × Cut)
def Valid (X : Path I) := (X.map Prod.fst).Nodup
def Free (X : Path I) (i : I) := i∉X.map Prod.fst

def Branch (B : Pool I) (i : I) (u : Cut) : Pool I :=
  fun b => B b ∧ shows u (b i)=1

def Test (X : Path I) (b : I → Side) := ∀ e∈X, shows e.2 (b e.1)=1
def At (B : Pool I) (X : Path I) : Pool I := fun b => B b ∧ Test X b

def Live (B : Pool I) := ∃ b, B b
def Varies (B : Pool I) (i : I) := ∃ b, B b ∧ ∃ c, B c ∧ b i≠c i
def Three (B : Pool I) (i : I) := ∀ v, ∃ b, B b ∧ b i=.omitOne v
def Pin (B : Pool I) (i : I) := ∃ b, B b ∧ ∃ v, b i=.one v

noncomputable def unit (p : Prop) : Nat := if p then 1 else 0
noncomputable def scan (B : Pool I) (i : I) (u : Cut) := unit (Live (Branch B i u))
noncomputable def span (B : Pool I) (i : I) := Greylag.four (scan B i)

theorem valid_more (h : Valid X) (m : Free X i) (u : Cut) : Valid ((i,u)::X) :=
  List.nodup_cons.mpr ⟨m,h⟩

theorem free_more (h : Free X i) (m : i≠j) (u : Cut) : Free ((j,u)::X) i := by
  simp [Free] at *
  exact ⟨m,h⟩

theorem first_test {b : I → Side} :
    Test ((i,u)::X) b ↔ Test X b ∧ shows u (b i)=1 := by
  simp [Test,and_comm]

theorem branch_at (B : Pool I) (X : Path I) (i : I) (u : Cut) :
    At B ((i,u)::X) = Branch (At B X) i u := by
  funext b;apply propext;simp only [At,Branch,first_test,and_assoc]

theorem commute (B : Pool I) (i j : I) (u v : Cut) :
    Branch (Branch B i u) j v = Branch (Branch B j v) i u := by
  funext b;apply propext;simp only [Branch,and_assoc,and_left_comm,and_comm]

theorem yes {p : Prop} (h : p) : unit p=1 := ite_eq_left h

theorem le_one (p : Prop) : unit p≤1 := by unfold unit;split <;> decide

theorem monotone {p q : Prop} (h : p → q) : unit p≤unit q := by
  unfold unit;split <;> split <;> grind

end Ternary.Rosella
