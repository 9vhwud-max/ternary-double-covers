import Ternary.SeabirdEquality

/-! Every active point of a mobile row neighbours a one-star zero. -/
namespace Ternary.Guira
open Lower Chart
set_option maxHeartbeats 3180000
set_option maxRecDepth 4096

open Greylag Rosella Piculet Seabird
variable {n : Nat} {q : Crane.Cuts n → Nat} {X : Crane.Cuts n}
variable {R : List (Row (Fin n))} {r : Row (Fin n)}
def Mobile (r : Row (Fin n)) := ∃ i, r i=2

theorem leaf (c : R.Pairwise Clash) (s : Valid X) (l : X.length=n) :
    (↑(Oropendola.price R X) : Int)=1+Piculet.score R X := by
  rw [Oropendola.exact_price c s,Oropendola.amount,l,Nat.sub_self,Nat.pow_zero]
  rfl

theorem shift (s : Valid X) (l : X.length=n) (z : ¬Trogon.Starred X)
    (u : Mobile r) (h : term r X=1) :
    ∃ (i : Fin n) (v : Fin 3) (Y : Crane.Cuts n),
      X.Perm ((i,some v)::Y) ∧ term r ((i,none)::Y)= -1 := by
  obtain ⟨i,a⟩ := u
  obtain ⟨v,b⟩ := complete s l i
  cases v with
  | none => exact (z ⟨i,b⟩).elim
  | some v =>
    have e := List.perm_cons_erase b
    refine ⟨i,v,_,e,?_⟩
    rw [permute r e,term,a] at h
    rw [term,a]
    simp [factor] at h ⊢
    omega

theorem warm (c : R.Pairwise Clash) (m : ∀ r∈R, Mobile r) :
    Warm (Oropendola.price R) := by
  intro X s l z y
  have a := leaf c s l
  have b := envelope c (complete s l)
  obtain ⟨r,t,u⟩ := visible (R:=R) (X:=X) (by omega)
  have g := only c (complete s l) t u
  obtain ⟨i,v,Y,e,h⟩ := shift s l z (m _ t) (by omega)
  refine ⟨by omega,i,v,Y,e,?_⟩
  have w : Valid ((i,none)::Y) :=
    (show Valid ((i,some v)::Y) from ((e.map Prod.fst).nodup_iff).mp s)
  have d : ((i,none)::Y).length=n :=
    (show ((i,some v)::Y).length=n from e.length_eq.symm.trans l)
  have f := leaf c w d
  rw [only c (complete w d) t (by rw [h];decide),h] at f
  omega

end Ternary.Guira
