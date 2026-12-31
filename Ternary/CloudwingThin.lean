import Ternary.DryadRich

/-! A thin box cannot hit two words of the same profile. -/
namespace Ternary.Cloudwing
open Cycle Lift
set_option maxHeartbeats 6650000
set_option maxRecDepth 6656

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail Sandwing Windhover Dryad
variable {d : Nat} {L : List Tile} {b : Tile} {x y : Pt}

theorem add_one (a : Hue) (b : Tile) : rank (.one a :: b) = rank b := by
  simp [rank,tri,pairs]

theorem add_pair (a : Hue) (b : Tile) : rank (.omitOne a :: b) = rank b+1 := by
  rcases hues a with rfl|rfl|rfl <;> simp [rank,tri,pairs] <;> omega

theorem fixed (r : rank b = 0) (v : inc b x = 1) (u : inc b y = 1) : x=y := by
  induction b generalizing x y with
  | nil => cases x <;> cases y <;> simp [inc] at v u ⊢
  | cons s b ih =>
    cases x with
    | nil => cases v
    | cons i x =>
      cases y with
      | nil => cases u
      | cons j y =>
        obtain ⟨h,m⟩ := split_inc v
        obtain ⟨k,n⟩ := split_inc u
        cases s with
        | omitOne a => simp [add_pair] at r
        | one a =>
          simp [Side.hit] at h k
          rw [add_one] at r
          rw [h,k,ih r m n]

theorem thin_injective (r : rank b ≤ 1) (v : inc b x=1) (u : inc b y=1)
    (z : ∀ i, x.count i = y.count i) : x=y := by
  induction b generalizing x y with
  | nil => cases x <;> cases y <;> simp [inc] at v u ⊢
  | cons s b ih =>
    cases x with
    | nil => cases v
    | cons i x =>
      cases y with
      | nil => cases u
      | cons j y =>
        obtain ⟨h,m⟩ := split_inc v
        obtain ⟨k,n⟩ := split_inc u
        cases s with
        | omitOne a =>
          rw [add_pair] at r
          have e := fixed (by omega : rank b = 0) m n
          subst y
          have j0 := z i
          by_cases f : j=i
          · rw [f]
          simp [f] at j0
        | one a =>
          rw [add_one] at r
          simp [Side.hit] at h k
          subst i j
          have w : ∀ l, x.count l = y.count l := by
            intro l
            have e := z l
            by_cases g : a=l <;> simp [g] at e <;> exact e
          rw [ih r m n w]

end Ternary.Cloudwing
