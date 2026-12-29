import Ternary.PiculetTerm

/-! A negative term has one star whose three replacements all have term one. -/
namespace Ternary.Piculet
open Lower Chart
set_option maxHeartbeats 3070000
set_option maxRecDepth 4096

open Greylag Rosella
variable {n : Nat} {I : Type}
open Trogon
variable [DecidableEq I] {X : Path I} {i : I}

theorem unused (f : Free X i) (v : Fin 3) : replaceStar X i v=X := by
  induction X with
  | nil => rfl
  | cons y Y ih =>
    obtain ⟨j,u⟩ := y
    have t : i≠j ∧ Free Y i := by simpa [Free] using f
    simp only [replaceStar,List.map_cons,ite_eq_right (Ne.symm t.1)] at *
    rw [ih t.2]

theorem raise (r : Row I) (s : Valid X) (h : term r X= -1) :
    ∃ i, (i,none)∈X ∧ ∀ v, term r (replaceStar X i v)=1 := by
  induction X with
  | nil => simp [term] at h
  | cons y Y ih =>
    obtain ⟨j,u⟩ := y
    obtain ⟨e,w⟩ : Free Y j ∧ Valid Y := List.nodup_cons.mp s
    rw [term] at h
    rcases values (r j) u with z|z|z
    · rw [z,Int.zero_mul] at h;contradiction
    · rw [z,Int.one_mul] at h
      obtain ⟨i,m,b⟩ := ih w h
      have g : j≠i := by
        intro t
        subst j
        exact e (List.mem_map.mpr ⟨(i,none),m,rfl⟩)
      refine ⟨i,List.mem_cons_of_mem _ m,?_⟩
      intro v
      change term r ((if j=i then (i,some v) else (j,u))::replaceStar Y i v)=1
      rw [ite_eq_right g,term,z,b,Int.one_mul]
    obtain ⟨rfl,p⟩ := negative _ _ z
    refine ⟨j,List.mem_cons_self,?_⟩
    intro v
    change term r ((if j=j then (j,some v) else (j,none))::replaceStar Y j v)=1
    rw [ite_eq_left rfl,unused e,term,p,Int.one_mul]
    rw [z,Int.neg_mul,Int.one_mul] at h;omega

end Ternary.Piculet
