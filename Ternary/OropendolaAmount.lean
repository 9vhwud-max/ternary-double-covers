import Ternary.PiculetSum

/-! Nonnegativity of shifted signed scores by downward induction from complete assignments. -/
namespace Ternary.Oropendola
open Lower Chart
set_option maxHeartbeats 3080000
set_option maxRecDepth 4096

open Greylag Rosella Piculet Rufous Cisticola Songlark
variable {n : Nat} {X Y : Crane.Cuts n} {i : Fin n}
variable {R : List (Row (Fin n))}
def amount (R : List (Row (Fin n))) (X : Crane.Cuts n) : Int :=
  (↑(2^(n-X.length) : Nat) : Int) + score R X

def price (R : List (Row (Fin n))) (X : Crane.Cuts n) := (amount R X).toNat

theorem share (R : List (Row (Fin n))) (s : Valid X) (e : Free X i) :
    total4 (fun u => amount R ((i,u)::X))=2*amount R X := by
  have l := length_le (valid_more s e none)
  rw [List.length_cons] at l
  have m := binary (by omega : X.length<n)
  have a := score_line R X i
  simp only [total4,amount,List.length_cons] at *
  omega

theorem nonneg {X : Crane.Cuts n} (c : R.Pairwise Clash) (s : Valid X) :
    0≤amount R X := by
  have w := length_le s
  by_cases z : X.length=n
  · have t := envelope c (complete s z)
    rw [amount,z,Nat.sub_self,Nat.pow_zero]
    omega
  obtain ⟨j,e⟩ := can_grow (X:=X) (by omega)
  have a := share R s e
  have b (u : Cut) := nonneg c (valid_more s e u)
  have := b none
  have := b (some 0)
  have := b (some 1)
  have := b (some 2)
  simp only [total4] at a
  omega
termination_by n-X.length
decreasing_by simp only [List.length_cons];omega

theorem exact_price (c : R.Pairwise Clash) (s : Valid X) :
    (↑(price R X) : Int)=amount R X := by
  have t := nonneg c s
  unfold price
  omega

end Ternary.Oropendola
