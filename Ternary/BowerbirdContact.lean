import Ternary.BowerbirdNear

/-! Two near fans spanning all axes must have intersecting boxes. -/
namespace Ternary.Bowerbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}
open Bustard
variable {G : List (List (Box (d+1)))} {u v : Fin d}

noncomputable def hint (B : List (Box d)) (i : Fin d) : Fin 3 :=
  if h : ∃ v, ∀ b∈B, axis b i=.one v then Classical.choose h else 0

theorem pinned (p : Panel B) (n : Fan B x) (i : Fin d) :
    PairsAt B i ∨ (Need B x i ∧ ∀ b∈B, axis b i=.one (hint B i)) := by
  rcases p i with k|k
  · exact .inl k
  have u : ∀ b∈B, axis b i=.one (hint B i) := by
    rw [hint,dite_eq_left k];exact Classical.choose_spec k
  obtain ⟨b,m⟩ := fan_nonempty n
  obtain ⟨j,_,_,r,_⟩ := n
  refine .inr ⟨⟨?_,?_⟩,u⟩
  · rintro rfl
    have y := Raven.source_pair p m r
    rw [u b m] at y;contradiction
  intro h
  have y := Raven.target_pair p m h
  rw [u b m] at y;contradiction

theorem meet_pairs (s t : Side) (a : zed s=0) (b : zed t=0) :
    ∃ v, s.hit v=1 ∧ t.hit v=1 := by
  cases s <;> cases t <;> rename_i v w <;> revert v w a b <;> decide +kernel

theorem contact (p : Panel A) (q : Panel B) (s : Twice A) (t : Twice B)
    (n : Near A x) (m : Near B x) (g : Joint A B x) :
    ∃ y : Point d, ∃ a∈A, ∃ b∈B, hit a y=1 ∧ hit b y=1 := by
  have v : Joint B A x := fun i => (g i).imp_right Or.symm
  obtain ⟨a,k,r⟩ := Bowerbird.two_letters p s n.1 m g (hint B)
  obtain ⟨b,l,u⟩ := Bowerbird.two_letters q t m.1 n v (hint A)
  have f (i : Fin d) : ∃ w, (axis a i).hit w=1 ∧ (axis b i).hit w=1 := by
    rcases pinned p n.1 i with h|⟨e,y⟩
    · rcases pinned q m.1 i with w|⟨e,z⟩
      · exact meet_pairs _ _ (h a k) (w b l)
      exact ⟨_,r i e,by rw [z b l];simp [Side.hit]⟩
    exact ⟨_,by rw [y a k];simp [Side.hit],u i e⟩
  let F := fun i => Classical.choose (f i)
  refine ⟨fromTable F,a,k,b,l,all_entries _ _ |>.mpr ?_,all_entries _ _ |>.mpr ?_⟩
  · intro i;rw [returns];exact (Classical.choose_spec (f i)).1
  intro i;rw [returns];exact (Classical.choose_spec (f i)).2

end Ternary.Bowerbird
