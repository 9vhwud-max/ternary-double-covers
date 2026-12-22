import Ternary.EmberFees

/-! Nine lower-dimensional instances without a constant-activity
assumption. A zero projected bin needs one filling mask. An excess
can always be clipped; the total fee is linear in the missing
activations, rather than in the number of tail points. -/
namespace Ternary.Ember
open Lower Chart Cycle DawnMix EmberAxis
set_option maxHeartbeats 2000000
variable {d : Nat} {A S M : List (Box (d+3))}

theorem gridSum (f : Letter → Letter → Point d → Nat) :
    grid (fun i j => volume (f i j)) = volume (fun x => grid (fun i j => f i j x)) := by
  simp only [grid,tri,volume_add]

theorem gridBound (r c : Nat) (f g h v : Letter → Letter → Nat)
    (b : ∀ i j, r ≤ f i j + (g i j + h i j) + v i j * c) :
    9*r ≤ grid f + grid g + grid h + grid v*c := by
  have s (i) : 3*r ≤ tri (f i) + tri (g i) + tri (h i) + tri (v i)*c := by
    have := b i 0;have := b i 1;have := b i 2
    simp only [tri,Nat.add_mul];omega
  have := s 0;have := s 1;have := s 2
  simp only [grid,tri,Nat.add_mul] at *
  omega

/-- Exact version: the exceptional profiles are charged jointly
over the nine bins. A mask costs only one deletion at an excess. -/
theorem variableNine (lo : Floor d) (h : Mixed (A++S) M) (p : Pairs A) :
    9*2^d ≤ A.length + cost S + cost M + volume (zeros A) +
      (3*volume (loss A) + volume (zeros A) + volume (burden S))*(d-1) := by
  let f := fun (i j : Letter) => (bins A tag i j).length
  let g := fun (i j : Letter) => (bins S line i j).length
  let u := fun (i j : Letter) => (bins M line i j).length
  let z := fun (i j : Letter) (x : Point d) => gap (half A x i j)
  let k := fun (i j : Letter) (x : Point d) => cuts (half A x i j) (ordinary S x i j)
  have a (i j) : 2^d ≤ f i j + (g i j + (u i j + volume (z i j))) + volume (k i j)*(d-1) := by
    have b := repaired lo (bins S line i j) (bins A tag i j ++ bins M line i j)
      (fun x => half A x i j) (fun x => (cell h p x i j).2.2.2)
    rw [List.length_append] at b
    unfold f g u z k ordinary
    omega
  have q := gridBound (2^d) (d-1) f g (fun i j => u i j + volume (z i j))
    (fun i j => volume (k i j)) a
  have d1 : grid (fun i j => u i j + volume (z i j)) =
      cost M + volume (zeros A) := by
    have v := gridSum z
    change _ = volume (zeros A) at v
    rw [←v]
    simp only [grid,tri,DawnMix.cost,u];omega
  have d2 : grid (fun i j => volume (k i j)) =
      3*volume (loss A) + volume (zeros A) + volume (burden S) := by
    rw [gridSum k]
    unfold k
    rw [funext (totalCuts h p),volume_add,volume_add,volume_mul]
  have ft : grid f = A.length := tagCount p
  rw [d1,d2,ft] at q
  change _ ≤ _ + grid g + _ + _ + _
  omega

theorem uniformNine (lo : Floor d) (h : Mixed (A++S) M) (p : Pairs A) :
    9*2^d ≤ A.length + cost S + cost M + volume (loss A)*(9*(d-1)+4) := by
  have v := variableNine lo h p
  have z := volume_le (fun x => (localFees h p x).1)
  have u := volume_le (fun x => (localFees h p x).2)
  rw [volume_mul] at z
  rw [volume_add,volume_mul] at u
  have a := Nat.mul_le_mul_right (d-1) (show 3*volume (loss A) + volume (zeros A) +
    volume (burden S) ≤ 9*volume (loss A) by omega)
  grind

theorem variableThreshold (lo : Floor d) (h : Mixed (A++S) M) (p : Pairs A)
    (q : cost S + cost M + volume (loss A)*(9*(d-1)+4) ≤ S.length + M.length + 2^d) :
    2^(d+3) ≤ (A++S).length + M.length := by
  have := uniformNine lo h p
  rw [List.length_append,Nat.pow_add];omega

theorem firstDeficit (lo : ∀ k, k < d+3 → Floor k) (h : Mixed (A++S) M) (p : Pairs A)
    {δ : Nat} (u : (A++S).length + M.length + δ = 2^(d+3)) :
    2^d + δ + S.length + M.length ≤ cost S + cost M + volume (zeros A) +
      (3*volume (loss A) + volume (zeros A) + volume (burden S))*(d-1) := by
  have := variableNine (lo d (by omega)) h p
  rw [List.length_append,Nat.pow_add] at u;omega

theorem pointDeficit (lo : Floor d) (h : Mixed (A++S) M) (p : Pairs A)
    (s : Points S) (m : Points M) {δ : Nat} (u : (A++S).length + M.length + δ = 2^(d+3)) :
    2^d + δ ≤ volume (loss A)*(9*(d-1)+4) := by
  have v := uniformNine lo h p
  rw [pointPrice s,pointPrice m] at v
  rw [List.length_append,Nat.pow_add] at u
  omega

end Ternary.Ember
