import Ternary.HawfinchKnot

/-! Paying for projected colours with both types of allowance. -/
namespace Ternary.Hawfinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

/-- Plain tests with one point allowance and a specified direction
with two allowances are proved together. -/
structure Leveling (d : Nat) : Prop where
  basic : ∀ A M : List (Box d), FlareCut.Balanced A →
    ¬Obstruction A (Solo A) → ∀ e, e≤1 → CheckAt A M e → Enough A M e
  spare : ∀ A M : List (Box d), FlareCut.Balanced A →
    ¬Obstruction A (Solo A) → ∀ i, ¬Heavy A i → Spare A M i → Enough A M 2

theorem zero_level : Leveling 0 :=
  ⟨fun _ _ p _ => at_zero.basic _ _ p (fun i => Fin.elim0 i),
    fun _ _ _ _ i => Fin.elim0 i⟩

theorem repair_point (p : FlareCut.Balanced L) (i : Fin (d+1)) (v : Fin 3)
    (x : Window d) (h : Paid L U (KiteFace.star i x)) :
    Paid (singles L i) (singles U i ++ KiteCore.bucket L i (.omitOne v)) x := by
  have hv := NovaCover.point p i v x
  unfold Paid at *
  rw [NovaCover.freeCount] at h
  have l (A M : List (Box d)) : Active.count (A++M) x=Active.count A x+Active.count M x := by
    simp [Active.count,total]
  rw [l]; omega

theorem price (ih : Leveling d) (p : FlareCut.Balanced L)
    (s : ¬Obstruction L (Solo L)) {w : Nat} (hw : w≤1)
    (a : ∀ x, w=0 ∨ HasStar x → Paid L U (KiteFace.star i x)) (v : Fin 3) :
    Enough (singles L i) (singles U i) (pop L i v+w) := by
  have g := ih.basic _ (singles U i ++ KiteCore.bucket L i (.omitOne v))
    (LimeFree.evenSingles p i) (mixed_child (child_free L i) s) w hw
    (fun x hx => repair_point p i v x (a x hx))
  unfold Enough at *
  rw [List.length_append,LimeFree.hueSize] at g
  rw [pop_hue]
  omega

theorem no_joint (ih : Leveling d) (p : FlareCut.Balanced L)
    (s : ¬Obstruction L (Solo L)) (h : SomeStar L U i) (t : ¬∃ k, Joint L i k) :
    Enough (singles L i) (singles U i) 1 :=
  ih.basic _ _ (LimeFree.evenSingles p i) (mixed_child (child_free L i) s)
    1 (by decide) (Hoopoe.single p h (fun _ e => t ⟨_,e⟩))

end Ternary.Hawfinch
