import Ternary.SkuaTrio

/-! Aggregation over the live lines of a panel. -/
namespace Ternary.Skua
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine

theorem funded_line (P Q : Nat) (h : Double L) (hj : J.Nodup) (hij : J⊆I)
    {i : Fin d} (hi : i∈J) (c : Window d) :
    panel P Q I c (fun v => live L v i * spent L J v) ≤
    panel P Q I c (fun v => live L v i * fund L J v) := by
  unfold panel
  apply grouped P Q i
  · intro v hs; simp [live,hs]
  · intro v hs
    have hg (z : Fin 3) : gate I c (child v i z) = gate I c v :=
      gate_invariant ((same I v).update (hij hi) _) c
    by_cases hz : units L v=[]
    · by_cases ho : (edges L v i).length%2=1
      · have ht := Nat.mul_le_mul_left (gate I c v) (live_charge h hj hi hs hz ho)
        simpa only [sum3,hg,live_child L v i hs,hz,List.length_nil,ite_true,ho,
          Nat.one_mul,Nat.mul_add] using ht
      · have he : (edges L v i).length%2=0 := by omega
        simp [sum3,live_child L v i hs,he]
    · have he : (units L v).length ≠ 0 := fun e => hz (List.eq_nil_of_length_eq_zero e)
      simp [sum3,live_child L v i hs,he]

theorem gather (P Q : Nat) (L : List (Box d)) (I J : List (Fin d))
    (c : Window d) (f : Weight d) :
    2*total J (fun i => panel P Q I c (fun v => live L v i*f v)) =
      panel P Q I c (fun v => useAt L J v*f v) := by
  unfold panel
  rw [←census_list P Q J (fun v i => gate I c v*(live L v i*f v)),←census_mul]
  apply congrArg; funext v
  have he (i : Fin d) : gate I c v*(live L v i*f v) = (gate I c v*f v)*live L v i := by
    ac_rfl
  simp only [he,total_scale,useAt]
  ac_rfl

theorem funded_weight (P Q : Nat) (h : Double L) (hj : J.Nodup) (hij : J⊆I)
    (c : Window d) :
    panel P Q I c (fun v => useAt L J v * spent L J v) ≤
    panel P Q I c (fun v => useAt L J v * fund L J v) := by
  rw [←gather,←gather]
  exact Nat.mul_le_mul_left _ (total_le _ _ _ (fun _ hi => funded_line P Q h hj hij hi c))

end Ternary.Skua
