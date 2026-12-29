import Ternary.DesertlarkFunded

/-! No lost rank when every target sees at most one discounted row. -/
namespace Ternary.Desertlark
open Lower Chart
set_option maxHeartbeats 3990000
set_option maxRecDepth 4096

open scoped Classical
open Fantailshrike Longbill Crowtit Hawkowl Torrentduck Shortwing Coalcrest
variable {d : Nat} {x y z : Window d} {s : Cut} {q : Window d}
variable {α : Type} {t : Window d → α} {a b : α} {P : List α}
variable {f : Window d → Int} {G E B : Window d → Prop}
theorem trivial_kernel (h : Sparse f G) (r : ∀ y, G y → t y∈P) (p : P.Nodup)
    (n : ∀ z, B z → Two G q z)
    (z0 : ∀ z, E z → run q f z=0)
    (w : ∀ z, ¬E z → ¬B z → Clear G q t z)
    (a : Extra q G E B t) (b : Scarce q G B)
    (x : Window d) : f x=0 := by
  have l := Crowtit.mono (grid d) (fun y _ => funded h a b y)
  rw [plus] at l
  have u := transfer h r p n z0 w
  have j := below (f:=fun y => f y*f y) (fun _ _ => square_nonneg _) (grid_mem x)
  apply Classical.byContradiction
  intro t
  have e := Int.mul_ne_zero t t
  have := square_nonneg (f x)
  omega

theorem single_discount (r : ∀ y, G y → t y∈P) (p : P.Nodup)
    (n : ∀ z, B z → Two G q z)
    (w : ∀ z, ¬E z → ¬B z → Clear G q t z)
    (a : Extra q G E B t) (b : Scarce q G B) :
    census 1 1 (ind G)≤census 1 1 (ind E) := by
  rw [← enum,← enum]
  apply Classical.byContradiction
  intro c
  obtain ⟨f,l,⟨x,j⟩,u⟩ := kernel (linear_run q)
    (List.filter_sublist.nodup (grid_nodup d)) (Nat.lt_of_not_ge c)
  have h : Sparse f G := by
    intro y z
    exact l y (by simp [z])
  have z0 (z) (e : E z) : run q f z=0 := u z (by simp [grid_mem z,e])
  exact j (trivial_kernel h r p n z0 w a b x)

end Ternary.Desertlark
