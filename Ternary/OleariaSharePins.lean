import Ternary.OleariaShareCount

/-! Smaller doubled selections are absent at a delayed threshold. -/
namespace Ternary.OleariaShare
open Cycle Lift
set_option maxHeartbeats 21470000
set_option maxRecDepth 21476

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
variable {a b t r j : Nat} {H J L : List (α → Bool)}
open NerineEvent NerineRegion NerineBudget
open OleariaFilter OleariaHold OleariaPins OleariaMinimal OleariaTrigger
open OleariaLimit OleariaSkip OleariaExtend OleariaRemaining
variable {f g : List (α → Bool) → Nat}
open OleariaFace OleariaCube OleariaOut OleariaIn

theorem receive_rate (v : 0<a) (h : Jump u a X P) (l : Delayed u a k X P)
    (e : S.Sublist P) : k*site (2*u) a X S≤receive u a X S := by
  unfold receive site
  by_cases t : a*bill X S=2*u
  · rw [ite_eq_left t,Nat.mul_one,Nat.one_mul]
    exact OleariaTrigger.minimum v (sub_jump h e) (sub_delay l e) (.refl _) t
  simp [t]

end Ternary.OleariaShare
