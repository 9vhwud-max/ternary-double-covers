import Ternary.OropendolaAmount

/-! A family of prices satisfying all splits and even the exact two replacement rule. -/
namespace Ternary.Oropendola
open Lower Chart
set_option maxHeartbeats 3080000
set_option maxRecDepth 4096

open Greylag Rosella Piculet Rufous Cisticola Songlark
variable {n : Nat} {X Y : Crane.Cuts n} {i : Fin n}
variable {R : List (Row (Fin n))}
theorem divide (c : R.Pairwise Clash) (s : Valid X) (e : Free X i) :
    Greylag.four (fun u => price R ((i,u)::X))=2*price R X := by
  have l := share R s e
  have a := exact_price c s
  have b (u : Cut) := exact_price c (valid_more s e u)
  have := b (some 0)
  have := b (some 1)
  have := b (some 2)
  have := b none
  simp only [total4,Greylag.four] at *
  omega

theorem high (c : R.Pairwise Clash) (s : Valid X) (w : X.length=n)
    (z : price R X=0) :
    ∃ i, (i,none)∈X ∧ ∀ v, price R (Trogon.replaceStar X i v)=2 := by
  have a := exact_price c s
  rw [amount,w,Nat.sub_self,Nat.pow_zero] at a
  obtain ⟨i,b,h⟩ := reversal c s (complete s w) (by omega)
  refine ⟨i,b,?_⟩
  intro v
  have e : (Trogon.replaceStar X i v).length=n := by simp [Trogon.replaceStar,w]
  rw [price,amount,e,Nat.sub_self,Nat.pow_zero,h]
  rfl

theorem quote (c : R.Pairwise Clash) : Crane.Quote (price R) := by
  refine ⟨?_,fun s _ e => divide c s e,?_⟩
  · intro X Y a
    unfold price amount
    rw [score_perm R a,a.length_eq]
  intro X s w _ z
  obtain ⟨i,b,t⟩ := high c s w z
  exact ⟨i,b,fun v => Nat.le_of_eq (t v).symm⟩

theorem single (c : R.Pairwise Clash) (i : Fin n) :
    (↑(price R [(i,none)]) : Int)=(↑(2^(n-1) : Nat) : Int)+score R [(i,none)] :=
  exact_price c (by simp [Valid])

theorem empty_score (R : List (Row (Fin n))) : score R []=↑R.length := by
  induction R with
  | nil => rfl
  | cons r R ih =>
    rw [Piculet.score,term,ih,List.length_cons]
    omega

theorem root (c : R.Pairwise Clash) : price R []=2^n+R.length := by
  have t := exact_price c (X:=[]) (by simp [Valid])
  rw [amount,List.length_nil,Nat.sub_zero,empty_score] at t
  omega

end Ternary.Oropendola
