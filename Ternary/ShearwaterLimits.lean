import Ternary.ShearwaterTable

/-! Control all three letter lengths with the least omission count. -/
namespace Ternary.Shearwater
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem limits {n f : Nat} {p q m : Fin 3 → Nat}
    (u : ∀ v, p v+m v+f=n+q v)
    (a : sum3 q=f) (e : f+sum3 m=2*n) (k : f=3 → ∀ v, q v=1)
    (z : ∀ v, m v≠1) :
    ∃ y, 3*p y+f≤n ∧ ∀ v, RowOK n f (p y) (m v) := by
  obtain ⟨y,l⟩ : ∃ y, p y≤p 0 ∧ p y≤p 1 ∧ p y≤p 2 := by
    by_cases t : p 0≤p 1 ∧ p 0≤p 2
    · exact ⟨0,by omega⟩
    by_cases w : p 1≤p 2
    · exact ⟨1,by omega⟩
    exact ⟨2,by omega⟩
  have := u 0;have := u 1;have := u 2
  unfold sum3 at *
  refine ⟨y,by omega,fun i => ?_⟩
  have zt := z i
  unfold RowOK limit
  split
  · next h =>
    have := k h 0;have := k h 1;have := k h 2
    rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl <;> omega
  rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl <;> omega

private theorem evaluate (x : Box (d+1)) (p : Point d) (i : Fin (d+1)) (v : Fin 3) :
    hit x (extendAt p i v) = (axis x i).hit v * hit (shrink x i) p := by
  induction d with
  | zero => rw [show i = 0 by omega]; rfl
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change x.1.hit p.1 * hit x.2 (extendAt p.2 j v) =
        (axis x.2 j).hit v * (x.1.hit p.1 * hit (shrink x.2 j) p.2)
      rw [ih, Nat.mul_left_comm]

theorem fixed_twice (p : Twice L) (i : Fin (d+1)) (v : Fin 3) :
    Twice (restrictList L i v) := by
  intro t
  have w : tally (restrictList L i v) t = tally L (extendAt t i v) := by
    change total (restrictList L i v) (fun b => hit b t) =
      total L (fun b => hit b (extendAt t i v))
    rw [restrict_total]
    apply congrArg (total L)
    funext c
    rw [evaluate]
  rw [w];exact p _

theorem partial_even (p : Twice A) : ∀ t, tally A t%2=0 := fun t => by have := p t;omega

end Ternary.Shearwater
