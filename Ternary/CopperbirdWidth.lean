import Ternary.MeadowlarkTariff

/-! An out-of-rank member raises every section it meets. -/
namespace Ternary.Copperbird
open Lower Chart
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

open Meadowlark
variable {d : Nat} {A : List (Box d)} {L : List (Box (d+1))}
def width (L : List (Box (d+1))) (i : Fin (d+1)) :=
  total L (fun x => 1+isPair (axis x i))

theorem width_sum (L : List (Box (d+1))) (i : Fin (d+1)) :
    width L i=sum3 (fun v => (restrictList L i v).length) := by
  have e (v : Fin 3) : (restrictList L i v).length =
      total L (fun x => (axis x i).hit v) := by
    have b := restrict_total L i v (fun _ => 1)
    simpa only [total_const,Nat.one_mul,Nat.mul_one] using b
  simp only [sum3,e,← total_plus,side_mass,width]

theorem widths (L : List (Box (d+1))) :
    sumI (width L)=total L (fun x => d+1+pairs x) := by
  unfold width
  rw [sumI_swap]
  simp only [sumI_add,uniform_sum,Nat.mul_one,sumI_pairs]

theorem surcharge {b k : Nat} (prev : StarFloor d b)
    (eq : ∀ A : List (Box d), StarLit A → A.length=b → ∀ y ∈ A, pairs y=k)
    (h : StarLit L) (i : Fin (d+1)) {x : Box (d+1)} (m : x∈L)
    (e : pairs (shrink x i)≠k) : 3*b+1+isPair (axis x i) ≤ width L i := by
  have r (v : Fin 3) : b+(axis x i).hit v ≤ (restrictList L i v).length := by
    have p := letters h i v
    have q := prev _ p
    have a : (axis x i).hit v=0 ∨ (axis x i).hit v=1 := by
      cases axis x i <;> simp only [Side.hit] <;> split <;> omega
    rcases a with a|a
    · omega
    have t : shrink x i ∈ restrictList L i v :=
      List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨m,by simp [a]⟩,rfl⟩
    have z : (restrictList L i v).length≠b := fun w => e (eq _ p w _ t)
    omega
  rw [width_sum,sum3]
  have := side_mass (axis x i)
  have r0 := r 0
  have r1 := r 1
  have r2 := r 2
  omega

theorem full_width {b k : Nat} (prev : StarFloor d b)
    (eq : ∀ A : List (Box d), StarLit A → A.length=b → ∀ y ∈ A, pairs y=k)
    (hk : k<d) (h : StarLit L) {x : Box (d+1)} (m : x∈L) (e : pairs x=d+1)
    (i : Fin (d+1)) : 3*b+2 ≤ width L i := by
  have r := pairs_shrink x i
  have y := pairs_le (shrink x i)
  have u : isPair (axis x i)≤1 := by cases axis x i <;> simp [isPair]
  have := surcharge prev eq h i m (by omega)
  omega

theorem aligned {b k : Nat} (prev : StarFloor d b)
    (eq : ∀ A : List (Box d), StarLit A → A.length=b → ∀ y ∈ A, pairs y=k)
    (h : StarLit L) {i : Fin (d+1)} (w : width L i≤3*b)
    {x : Box (d+1)} (m : x∈L) : pairs x=k+isPair (axis x i) := by
  rw [pairs_shrink x i]
  by_cases e : pairs (shrink x i)=k
  · rw [e]
  have := surcharge prev eq h i m e
  omega

end Ternary.Copperbird
