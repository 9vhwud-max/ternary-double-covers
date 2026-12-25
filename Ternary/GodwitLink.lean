import Ternary.GodwitFan

/-! The projection of the old sheet is the parity sum of the three new sheets. -/
namespace Ternary.Godwit
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

variable {R : Box d → Nat}

theorem sum_mono (p q : Z → Nat) (m : ∀ x, p x≤q x) : sum3 p≤sum3 q :=
  Nat.add_le_add (Nat.add_le_add (m 0) (m 1)) (m 2)

theorem sum_abc (a b c : Z → Nat) :
    sum3 (fun v => a v+b v+c v) = sum3 a+sum3 b+sum3 c := by
  simp only [sum3]; omega

theorem score_floor (L : List (Box d)) (f : Narrow F l) (r : Thick R l) (i j : Fin d) :
    area L F i j ≤ score L F R l i j := by
  let g (v w x : Z) := face L (layer F R l x) i j v w % 2
  have h (v w) : face L F i j v w%2≤sum3 (g v w) := by
    have p := layer_face L f r i j v w
    simp only [sum3,g] at p ⊢; omega
  have t (v) : dots2 L F i j v ≤ sum3 (fun x => dots2 L (layer F R l x) i j v) := by
    refine Nat.le_trans (sum_mono _ _ (h v)) ?_
    simp only [sum3,g,dots2]; omega
  refine Nat.le_trans (sum_mono _ _ t) ?_
  simp only [sum3,area,score]; omega

theorem dominant {X Y Z W : Box d → Nat}
    (g : ∀ v w, face L X i j v w%2 ≤ face L Y i j v w%2+
      face L Z i j v w%2+face L W i j v w%2) :
    area L X i j ≤ area L Y i j + area L Z i j + area L W i j := by
  have t (v) : dots2 L X i j v ≤ dots2 L Y i j v+dots2 L Z i j v+dots2 L W i j v := by
    refine Nat.le_trans (sum_mono _ _ (g v)) ?_
    simp only [sum3,dots2]; omega
  unfold area; rw [← sum_abc]
  exact sum_mono _ _ t

theorem score_comp (L : List (Box d)) (f : Narrow F l) (r : Thick R l)
    {x y z : Z} (a : y≠x) (b : z≠x) (c : y≠z) (i j : Fin d) :
    area L (layer F R l x) i j ≤ area L F i j+
      area L (layer F R l y) i j+area L (layer F R l z) i j := by
  apply dominant
  intro v w
  have h := layer_face L f r i j v w
  rw [perm3 _ a b c] at h; omega

theorem panel_link (L : List (Box d)) (f : Narrow F l) (r : Thick R l)
    {x y z : Z} (a : y≠x) (b : z≠x) (c : y≠z)
    (n : total L (layer F R l z)=0) (i j : Fin d) :
    EqPanel L F (layer F R l x) (layer F R l y) i j := by
  intro v w
  have t := layer_face L f r i j v w
  rw [perm3 _ a b c] at t
  have := face_sub L (layer F R l z) i j v w
  have := freq_sub L (layer F R l z) i v
  omega

def due (L : List (Box d)) (F R : Box d → Nat) (l i j k : Fin d) :=
  bill (score L F R l i j)+bill (score L F R l i k)+bill (score L F R l j k)

theorem Fan.thin_bill (H : Fan L F R l i j k)
    (e : ∀ x y : Z, x≠y → 6≤total L (layer F R l x) → 6≤total L (layer F R l y) → False) :
    bill (score L F R l i j)+1 ≤
      sum3 (fun x => on (area L (layer F R l x) i j)) := by
  have h := score_floor L H.f H.r i j
  rw [H.old.four] at h
  have g {x y z : Z} (a : y≠x) (b : z≠x) (c : y≠z) :=
    score_comp L H.f H.r a b c i j
  have r := g (x:=0) (y:=1) (z:=2) (by decide) (by decide) (by decide)
  have s := g (x:=1) (y:=0) (z:=2) (by decide) (by decide) (by decide)
  have t := g (x:=2) (y:=0) (z:=1) (by decide) (by decide) (by decide)
  rw [H.old.four] at r s t
  refine single _ _ _ (H.even 0).scores (H.even 1).scores (H.even 2).scores h r s t ?_ ?_ ?_
  · exact fun a b => e 0 1 (by decide) ((H.even 0).six a) ((H.even 1).six b)
  · exact fun a b => e 0 2 (by decide) ((H.even 0).six a) ((H.even 2).six b)
  · exact fun a b => e 1 2 (by decide) ((H.even 1).six a) ((H.even 2).six b)

end Ternary.Godwit
