import Ternary.RailReserve

/-! A two-element fibre with even one-letter sections survives joint cuts. -/
namespace Ternary.Ouzel
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit Rail

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

/-- A pair face whose nonempty fibres have size two and stay even
under each individual cut outside the pair. -/
structure Dimer (L : List (Box d)) (F : Box d → Nat) (i j : Fin d) : Prop where
  small : ∀ v w, face L F i j v w≤2
  even : ∀ v w, face L F i j v w%2=0
  further : ∀ k, i≠k → j≠k → ∀ v w u, cells L F i j k v w u%2=0

theorem overlap (L : List (Box d)) (F : Box d → Nat) (i j k l : Fin d) (v w u x : Z) :
    cells L F i j k v w u+cells L F i j l v w x ≤
    face L F i j v w+cells L (tap F l x) i j k v w u := by
  unfold cells face tap
  rw [←total_plus,←total_plus]
  apply total_le; intro b _
  rcases hit_bit b l x with y|y <;> rcases hit_bit b k u with z|z <;>
    simp only [y,z,Nat.mul_one,Nat.mul_zero,Nat.zero_mul] <;> omega

theorem Dimer.cut (H : Dimer L F i j) (il : i≠l) (jl : j≠l) (x : Z) :
    Dimer L (tap F l x) i j := by
  have eq (v w) : face L (tap F l x) i j v w=cells L F i j l v w x :=
    by
      unfold cells face tap
      apply same; intro b _
      rw [Nat.mul_right_comm (F b) (touch b l x),Nat.mul_right_comm _ (touch b l x)]
  have m (v w) : face L (tap F l x) i j v w≤face L F i j v w := by
    rw [eq]; exact cells_sub L F i j l v w x
  refine ⟨fun v w => Nat.le_trans (m v w) (H.small v w),?_,?_⟩
  · intro v w; rw [eq]; exact H.further l il jl v w x
  intro k ik jk v w u
  have a := H.even v w
  have b := H.small v w
  have c := H.further l il jl v w x
  have e := H.further k ik jk v w u
  have f := cells_sub L F i j k v w u
  have g := cells_sub L F i j l v w x
  have q := cells_sub L (tap F l x) i j k v w u
  rw [eq] at q
  have z := overlap L F i j k l v w u x
  have y : cells L (tap F l x) i j k v w u ≤ cells L F i j k v w u := by
    unfold cells face tap
    apply total_le; intro b _
    rcases hit_bit b l x with s|s <;> simp [s]
  omega

end Ternary.Ouzel
