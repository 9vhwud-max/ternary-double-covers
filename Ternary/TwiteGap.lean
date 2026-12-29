import Ternary.TwitePack

/-! Uniform exponential deficit and failure in every dimension from seven on. -/
namespace Ternary.Twite
open Lower Chart
set_option maxHeartbeats 3110000
set_option maxRecDepth 4096

open Greylag Rosella Piculet Seedeater
variable {m n k : Nat} {R : List (Row (Fin m))} {S : List (Row (Fin n))}
structure Regular (p : Crane.Cuts n → Nat) : Prop extends Crane.Quote p where
  all : ∀ {X i}, Valid X → Free X i →
    Greylag.four (fun u => p ((i,u)::X))=2*p X

theorem regular (c : S.Pairwise Clash) : Regular (Oropendola.price S) :=
  ⟨Oropendola.quote c,Oropendola.divide c⟩

theorem cyclic : Discount 2 7 Yellowhammer.base := by
  intro i
  rw [Yellowhammer.minus,Yellowhammer.length]
  decide

theorem gap (l : 7*(k+1)≤n) :
    ∃ p : Crane.Cuts n → Nat, Regular p ∧ p []=2^n+7^(k+1) ∧
      ∀ i, p [(i,none)]+2*7^k≤2^(n-1) := by
  obtain ⟨S,c,w,z⟩ := pack (by decide : 2≤7) Yellowhammer.clear cyclic l
  rw [Yellowhammer.length] at w
  refine ⟨Oropendola.price S,regular c,by rw [Oropendola.root c,w],?_⟩
  intro i
  have t := Oropendola.single c i
  have m := z i
  rw [w,Nat.pow_succ] at m
  omega

theorem failure (l : 7≤n) : ¬Crane.Standard n := by
  obtain ⟨p,u,_,w⟩ := gap (n:=n) (k:=0) (by omega)
  intro q
  obtain ⟨i,h⟩ := q p u.toQuote
  have := w i
  omega

end Ternary.Twite
