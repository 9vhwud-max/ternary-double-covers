import Ternary.ShearwaterLimits

/-! Combine the two bounds, distinguishing genuine and free sections. -/
namespace Ternary.Shearwater
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


open MintDual

theorem ledger {T n f b W F S : Nat} {m X : Fin 3 → Nat}
    (t : 0<T) (s : 10≤n ∧ n≤12)
    (l : 3≤f) (u : 3*b+f≤n) (e : f+sum3 m=2*n)
    (p : ∀ v, RowOK n f b (m v))
    (z : W=F+sum3 X) (a : F≤S+T*b)
    (g : 16*S≤T*basic f) (q : ∀ v, 16*X v≤T*rate (m v))
    (k : T*2*n≤W) : f=n ∧ ∃ v, m v=n := by
  rcases table s l u e (p 0) (p 1) (p 2) with j|⟨j,r⟩
  · have h := Nat.mul_lt_mul_of_pos_left j t
    simp only [Nat.mul_add,Nat.mul_left_comm T 16,←Nat.mul_assoc T 32] at h
    have eq : T*32*n=16*(T*2*n) := by rw [show (32:Nat)=16*2 from rfl];ac_rfl
    rw [eq] at h
    have := q 0;have := q 1;have := q 2
    unfold sum3 at z
    omega
  refine ⟨j,?_⟩
  rcases r with v|v|v
  · exact ⟨0,v⟩
  · exact ⟨1,v⟩
  exact ⟨2,v⟩

def Bound (d : Nat) := ∀ A : List (Box d), Twice A → A.length≤12 → ReadyGroup A

theorem layer (ih : Bound d) (p : Twice A) (s : A.length≤12) :
    16*CometCore.weight A ≤ 2^d*rate A.length := by
  have f := (ih _ p s).1
  have r := Nova.rate d (partial_even p) (by omega)
  have := NovaCover.dominates A
  by_cases q : MintDual.basic A.length ≤ 16*A.length
  · rw [rate,Nat.min_eq_left q];omega
  rw [rate,Nat.min_eq_right (Nat.le_of_not_ge q),Nat.mul_left_comm]
  omega

end Ternary.Shearwater
