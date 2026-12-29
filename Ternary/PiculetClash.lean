import Ternary.PiculetFlip

/-! Complementary fixed pairs make active rows disjoint at complete assignments. -/
namespace Ternary.Piculet
open Lower Chart
set_option maxHeartbeats 3070000
set_option maxRecDepth 4096

open Greylag Rosella
variable {n : Nat} {I : Type}
open Rufous Cisticola Songlark
def Clash (r s : Row I) :=
  ∃ i, (r i=0 ∧ s i=1) ∨ (r i=1 ∧ s i=0)

def Complete (X : Path I) := ∀ i, ∃ v, (i,v)∈X

def score : List (Row I) → Path I → Int
  | [], _ => 0
  | r::R, X => term r X + score R X

theorem complete {X : Crane.Cuts n} (s : Valid X) (w : X.length=n) : Complete X := by
  intro i
  have y : i∈X.map Prod.fst := by
    apply Classical.byContradiction
    intro e
    have t := length_le (valid_more s (show Free X i from e) none)
    rw [List.length_cons,w] at t
    omega
  obtain ⟨⟨_,u⟩,m,rfl⟩ := List.mem_map.mp y
  exact ⟨u,m⟩

theorem complete_after [DecidableEq I] {X : Path I} (m : Complete X) (i : I) (v : Fin 3) :
    Complete (Trogon.replaceStar X i v) := by
  intro j
  obtain ⟨u,w⟩ := m j
  by_cases e : j=i
  · subst j
    exact ⟨some v,List.mem_map.mpr ⟨(i,u),w,ite_eq_left rfl⟩⟩
  exact ⟨u,List.mem_map.mpr ⟨(j,u),w,ite_eq_right e⟩⟩

variable {r s : Row I} {R : List (Row I)} {X : Path I}

theorem disjoint (e : Clash r s) (m : Complete X) :
    term r X=0 ∨ term s X=0 := by
  obtain ⟨i,h⟩ := e
  obtain ⟨v,a⟩ := m i
  rcases h with ⟨b,c⟩|⟨b,c⟩ <;> rcases pair v with t|t
  · exact .inl (vanishes r a (by rw [b];exact t))
  · exact .inr (vanishes s a (by rw [c];exact t))
  · exact .inr (vanishes s a (by rw [c];exact t))
  exact .inl (vanishes r a (by rw [b];exact t))

theorem zero_score (q : ∀ r∈R, term r X=0) : score R X=0 := by
  induction R with
  | nil => rfl
  | cons a R ih =>
    rw [score,q a List.mem_cons_self,Int.zero_add]
    exact ih fun r m => q r (List.mem_cons_of_mem _ m)

theorem only (c : R.Pairwise Clash) (m : Complete X) (a : r∈R) (z : term r X≠0) :
    score R X=term r X := by
  induction R with
  | nil => contradiction
  | cons y R ih =>
    obtain ⟨h,q⟩ := List.pairwise_cons.mp c
    rcases List.mem_cons.mp a with e|t
    · subst y
      rw [score,zero_score (fun s b => (disjoint (h s b) m).resolve_left z),Int.add_zero]
    rw [score,(disjoint (h r t) m).resolve_right z,Int.zero_add]
    exact ih q t

theorem visible (e : score R X≠0) : ∃ r∈R, term r X≠0 := by
  apply Classical.byContradiction
  intro b
  exact e (zero_score fun r m => Classical.byContradiction fun t => b ⟨r,m,t⟩)

end Ternary.Piculet
