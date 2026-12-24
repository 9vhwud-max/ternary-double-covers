import Ternary.VioletDepth

/-! Retain just the singleton side of the common partner, sharpening the lower bound. -/
namespace Ternary.Violet
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t r b c i j : I} {u v : Letter}

def saved (j : I) (L : List (Box 6)) (s t : I) (u : Letter) :=
  total L (fun x => (axis x s).hit u * ((1-bit x j)*rate (.main j) s t x))

theorem saved_add (j : I) (L : List (Box 6)) (s t : I) :
    saved j L s t 0 + saved j L s t 1 + saved j L s t 2 =
      total L (fun x => (1-bit x j)*((1+bit x s)*rate (.main j) s t x)) := by
  simp only [saved,← total_plus]
  apply congrArg (total L); funext x
  rw [← Nat.add_mul,← Nat.add_mul,side_mass,Nat.mul_left_comm]; rfl

theorem Place.saved (p : Place L s u t (.main j)) : saved j L s t u = 52 := by
  cases p with
  | @main a b c _ f =>
    have k : ∀ x : Box 6, pairs x - (bit x s + bit x t) =
        bit x a+bit x b+bit x c+bit x j := by
      intro x; have := f.sep.mass x; omega
    simp only [Violet.saved,rate,k,good]
    exact f.cost (fun a b c i j => (1-j)*token (decide (j=1 ∨ 3 ≤ a+b+c+j)) i)

theorem reserve (x : ∀ u, Place L s u t (.main j))
    (y : ∀ v, Place L t v s (.main j)) : 39 ≤ short L j := by
  have p : saved j L s t 0 + saved j L s t 1 + saved j L s t 2 +
      (saved j L t s 0 + saved j L t s 1 + saved j L t s 2) ≤ 8 * short L j := by
    rw [saved_add,saved_add,short,← total_plus,← total_scale]
    apply total_le; intro b _
    rw [← Nat.mul_add, Nat.mul_comm 8]
    exact Nat.mul_le_mul_left _ (once (.main j) s t b)
  rw [(x 0).saved,(x 1).saved,(x 2).saved,(y 0).saved,(y 1).saved,(y 2).saved] at p
  omega

/-- Two directions whose three sections all have size 41 force the known
six-dimensional upper bound. At equality a third direction is also full. -/
theorem two_full (h : Double L) (x : Full L s) (y : Full L t) (ne : s≠t) :
    81 ≤ L.length ∧ (L.length=81 → ∃ j, s≠j ∧ t≠j ∧ Full L j) := by
  obtain ⟨q,a,b⟩ := synchronized h x y ne
  cases q with
  | hub => exact False.elim (no_center_pair h y ne a)
  | side k l =>
    have r := paired_price a b (by intro e; cases e)
    change 6*112 ≤ 8*L.length at r
    exact ⟨by omega,fun z => False.elim (by omega)⟩
  | main j =>
    have m := reserve a b
    have d := depth_short L j
    obtain ⟨l,e⟩ := depth_min h j
    refine ⟨by omega,fun z => ?_⟩
    have w := (a 0).link h 0
    simp only [sees] at w
    exact ⟨j,w.2.2.1,w.2.2.2.1,e.mp (by omega)⟩

end Ternary.Violet
