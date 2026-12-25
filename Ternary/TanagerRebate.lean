import Ternary.TanagerPairs

/-! Bonus prices on the three sections of a single axis. -/
namespace Ternary.Tanager
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle
open Hazel (sumCuts cut_add cut_mul mod32)
variable {A : List (Box 6)} {L : List (Box 7)} {M : List (Box 8)}

def atAxis (L : List (Box 7)) (i : Fin 7) :=
  sum3 fun v => edgeFee (restrictList L i v)

theorem rebate (h : Double L) (i : Fin 7) :
    594≤atAxis L i ∧
    (C L 0=0 → Xi L i≤3 → 594+12*Xi L i≤atAxis L i) ∧
    (C L 0=2 → (Xi L i≤2 → 606≤atAxis L i) ∧ 606≤atAxis L i+12*Xi L i) := by
  have y := source_sum L i
  simp only [sum3,Harrier.src] at y
  have p := one_cut L i 0; have q := one_cut L i 1; have r := one_cut L i 2
  have v := edge6 (restrict_double h i 0)
  have w := edge6 (restrict_double h i 1)
  have u := edge6 (restrict_double h i 2)
  simp only [atAxis,sum3]
  refine ⟨by omega,?_,?_⟩
  · intro a b
    have e (v : Z) (x : C (restrictList L i v) 0≤C L 0+Xi L i) :
        198+6*C (restrictList L i v) 0≤edgeFee (restrictList L i v) := by
      have := edge6 (restrict_double h i v)
      by_cases g : C (restrictList L i v) 0=0
      · omega
      have : C (restrictList L i v) 0=2 := by omega
      omega
    have := e _ p; have := e _ q; have := e _ r; omega
  intro a
  have e : Xi L i≤2 → 606≤edgeFee (restrictList L i 0)+
      edgeFee (restrictList L i 1)+edgeFee (restrictList L i 2) := by
    intro b
    have eq : Xi L i=0 ∨ Xi L i=1 ∨ Xi L i=2 := by omega
    rcases eq with k|k|k <;> omega
  exact ⟨e,by omega⟩

end Ternary.Tanager
