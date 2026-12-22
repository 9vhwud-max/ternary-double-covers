import Ternary.HaloPlane
import Ternary.HaloPure
import Ternary.HaloClip

/-! Pricing all 27 lines of an arbitrary three-coordinate prefix. -/
namespace Ternary.Halo
open Lower Chart DawnMix EmberPattern FlarePick GaleTie HaloClip
set_option maxHeartbeats 2600000
variable {α : Type} (L : List α) (u v w : α → Side) (m : α → Nat)

def faults := charge L u v w m + charge L v w u m + charge L w u v m

theorem discount :
    2*(dual L v w m + dual L w u m + dual L u v m) +
        lineSum L u v w m + 4*tax L u v w m ≤ 24*marked L m ∧
    tax L u v w m = single L u m + single L v m + single L w m := by
  induction L with
  | nil => exact ⟨Nat.le_refl _,rfl⟩
  | cons b L ih =>
    simp only [dual,lineSum,FlarePick.bill,tax,single,marked,total_cons] at *
    rcases Flare.sizes (u b) with a|a <;> rcases Flare.sizes (v b) with c|c <;>
      rcases Flare.sizes (w b) with d|d <;> simp only [l,singles,a,c,d] at * <;> omega

theorem audit (j : I) :
    unit L u v m j ≤ single L u m ∧
    single L u m ≤ tri (unit L u v m) := by
  induction L with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons b L ih =>
    have hi (s : Side) (j : I) : s.hit j = 0 ∨ s.hit j = 1 := by
      cases s with
      | one i | omitOne i => revert i j;decide
    constructor
    · simp only [unit,single,total_cons]
      apply Nat.add_le_add _ ih.1
      rcases hi (v b) j with e|e <;> simp [e]
    have t := Nat.mul_le_mul_left ((2-size (u b))*(m b%2))
      (show 1 ≤ size (v b) by have := Flare.sizes (v b);omega)
    simp only [unit,single,tri,size,total_cons] at *
    grind

variable {A M : List α} {u v w : α → Side} {m : α → Nat}

theorem twoOrZero (h : fits A M u v w m) : single A u m ≠ 1 := by
  intro n
  have t (j : I) : unit A u v m j = 0 := by
    have := (audit A u v m j).1;have := neverOne h j;omega
  have := (audit A u v m 0).2
  simp only [tri,t] at this
  omega

theorem price (h : fits A M u v w m) :
    162 + 4*tax A u v w m ≤ 24*(marked A m + marked M m) + 6*faults A u v w m ∧
    27 ≤ 3*tax M u v w m + 2*tax A u v w m + 3*faults A u v w m ∧
    (tax A u v w m ≤ 3 → faults A u v w m = 0 → 9 ≤ tax M u v w m) ∧
    (tax A u v w m = 0 → faults A u v w m ≤ 1 → 9 ≤ tax M u v w m) ∧
    tax A u v w m ≠ 1 := by
  have p := slab h
  have q := slab (turn h)
  have s := slab (turn (turn h))
  have a := (slab (mirror h)).1
  have b := (slab (mirror (turn h))).1
  have c := (slab (mirror (turn (turn h)))).1
  rw [←(swaps M u v w m).2,(swaps A w v u m).1] at a
  rw [←(swaps M v w u m).2,(swaps A u w v m).1] at b
  rw [←(swaps M w u v m).2,(swaps A v u w m).1] at c
  have d := discount A u v w m
  have e := (budget M u v w m).1
  have g : left M u v w m ≤ marked M m := by
    unfold left marked
    apply total_le;intro r _;unfold cheap;split <;> omega
  have f := (toll M u v w m).1
  unfold lineSum at d
  unfold planeSum at f
  unfold faults
  have := twoOrZero h;have := twoOrZero (turn h);have := twoOrZero (turn (turn h))
  omega

end Ternary.Halo
