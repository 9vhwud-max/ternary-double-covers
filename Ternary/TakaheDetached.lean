import Ternary.TakaheDirection

/-! At the minimal four-square price the mask line has a separate direction. -/
namespace Ternary.Takahe
open Lower Chart
set_option maxHeartbeats 2540000
set_option maxRecDepth 4096

open Joint hiding row D
open DawnMix Hillstar Woodhen
variable {d : Nat} {A U : List (Box (d+1))}

/-- At the four-square row, no square can point along the sole line mask. -/
theorem detached {S M : List (Box 3)} (h : Mixed S M)
    (a : C S 0=0) (b : C S 1=0) (c : C S 2=4)
    (u : C M 0=1) (v : C M 1=1)
    (j : Fin 3) (z : 0<D M 1 j) : D S 2 j=0 := by
  let g := fun i => if D M 1 i=0 ∧ D S 2 i=3 then 1 else 0
  have co : Woodhen.cost S M=6 := by unfold Woodhen.cost; omega
  have l (i) : D S 1 i=0 := by have := degree_le S 1 i; omega
  have hg (i) : 0<g i → Tight S i := by
    have := l i
    unfold g
    split
    · rename_i y
      exact fun _ => ⟨l i,y.2,(cuts h i).2 (by omega)⟩
    · omega
  have y := thin h g (by intro i; unfold g; split <;> omega) hg
  have w : sumI (fun i : Fin 3 => 4*1 + (if i=j then D S 2 j else 0)) ≤
      sumI (fun i => D S 2 i + 4*D M 1 i + g i) := by
    apply sumI_mono
    intro i
    by_cases f : i=j
    · subst i; simp; omega
    have k := (cuts h i).1
    have := l i
    simp only [f,ite_false]
    unfold g
    split <;> omega
  have e : sumI (fun i => if i=j then D S 2 j else 0) = D S 2 j := by
    have d0 : (fun i => if i=j then D S 2 j else 0) =
        (fun i => D S 2 j * (if i=j then 1 else 0)) := by
      funext i; split <;> simp
    rw [d0,sumI_mul,sumI_delta,Nat.mul_one]
  simp only [sumI_add,sumI_mul,degree_sum,e,Myrtle.sumOne] at w
  have := square_direction h a b j
  omega

end Ternary.Takahe
