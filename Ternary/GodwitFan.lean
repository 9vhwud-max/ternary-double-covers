import Ternary.GodwitBill

/-! Splitting old and new occurrences across a fourth direction. -/
namespace Ternary.Godwit
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

variable {R : Box d → Nat}

def layer (F R : Box d → Nat) (l : Fin d) (x : Z) : Box d → Nat :=
  tap (fun b => F b+R b) l x

def Narrow (F : Box d → Nat) (l : Fin d) := ∀ b, F b≠0 → wide b l=0

theorem layer_mass (L : List (Box d)) (f : Narrow F l) (r : Thick R l) :
    sum3 (fun x => total L (layer F R l x)) = total L F+2*total L R := by
  have h := mass_at L F l 0 f
  have g := mass_at L R l 1 r
  have t (x) : total L (layer F R l x) = freqAt L F l x + freqAt L R l x := by
    unfold layer tap freqAt
    simp only [Nat.add_mul,total_plus]
  simp only [sum3,t] at h g ⊢
  omega

theorem layer_le (L : List (Box d)) (F R : Box d → Nat) (l : Fin d) (x : Z) :
    total L (layer F R l x) ≤ total L F+total L R := by
  rw [← total_plus]; exact freq_sub L _ l x

theorem layer_share (L : List (Box d)) (F R : Box d → Nat) (l : Fin d) (x : Z) :
    total L (layer F R l x) ≤ total L R + total L (fun b => min (F b) (layer F R l x b)) := by
  rw [← total_plus]
  exact total_le L _ _ (fun b _ => by
    rcases hit_bit b l x with a|a <;> simp only [layer,tap,a,Nat.mul_zero,Nat.mul_one] <;> omega)

theorem layer_face (L : List (Box d)) (f : Narrow F l) (r : Thick R l)
    (i j : Fin d) (v w : Z) :
    sum3 (fun x => face L (layer F R l x) i j v w) =
      face L F i j v w+2*face L R i j v w := by
  let g (A : Box d → Nat) := fun b => A b*touch b i v*touch b j w
  have f' : Narrow (g F) l := fun b e => f b (by intro t; simp [g,t] at e)
  have r' : Thick (g R) l := fun b e => r b (by intro t; simp [g,t] at e)
  have z (x) : face L (layer F R l x) i j v w=total L (layer (g F) (g R) l x) := by
    unfold face
    apply same; intro b _
    simp only [g,layer,tap,← Nat.add_mul]
    rw [Nat.mul_right_comm (_+_) (touch b l x),Nat.mul_right_comm _ (touch b l x)]
  simp only [z]
  exact layer_mass L f' r'

def score (L : List (Box d)) (F R : Box d → Nat) (l i j : Fin d) :=
  sum3 (fun x => area L (layer F R l x) i j)

theorem score_flip (L : List (Box d)) (F R : Box d → Nat) (l i j : Fin d) :
    score L F R l i j = score L F R l j i := by
  unfold score; simp only [area_flip L _ i j]

structure Fan (L : List (Box d)) (F R : Box d → Nat) (l i j k : Fin d) : Prop where
  old : FiveWay L F i j k
  f : Narrow F l
  r : Thick R l
  even : ∀ x, Sheet L (layer F R l x) i j k

theorem Fan.flip (H : Fan L F R l i j k) : Fan L F R l i k j :=
  ⟨H.old.flip,H.f,H.r,fun x => (H.even x).flip⟩

theorem Fan.roll (H : Fan L F R l i j k) : Fan L F R l j k i :=
  ⟨H.old.roll,H.f,H.r,fun x => (H.even x).roll⟩

end Ternary.Godwit
