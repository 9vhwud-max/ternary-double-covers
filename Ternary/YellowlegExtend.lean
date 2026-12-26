import Ternary.YellowlegCorner

/-! A local list of partners extends exactly under the erasure inequalities. -/
namespace Ternary.Yellowleg
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery Warbler Lapwing
variable {d : Nat} {α β : Type}

theorem held_full (H : Fan d) {y : Point d} (e : hit (face d) y ≠ 0) :
    hit (face d) y = 1 ∧
    total (Lapwing.group d) (fun x => accepts x (H x) y) = 1 := by
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    have a : y.1 ≠ 0 := by
      intro b
      simp [face,hit,Side.hit,b] at e
    have k : hit (face (d+1)) y = hit (face d) y.2 := by
      simp [face,hit,Side.hit,a]
    rw [k] at e ⊢
    have t (i : Bool) := ih (fun x => (H (i,x)).2) e
    refine ⟨(t false).1,?_⟩
    rw [fork]
    rcases (show y.1 = 1 ∨ y.1 = 2 by omega) with g|g
    · simpa [accepts,g,hue,total_const] using (t false).2
    · simpa [accepts,g,hue,total_const] using (t true).2

theorem admissible (H : Fan d) :
    Admits H ↔ ∀ y, tally (deck H) y ≤ 2 := by
  constructor
  · intro v y
    rw [deck_count]
    by_cases e : hit (face d) y = 0
    · rw [e,Nat.zero_add]; exact v y e
    obtain ⟨a,b⟩ := held_full H e
    rw [a,b]; decide
  · intro v y e
    have z := v y
    rw [deck_count,e,Nat.zero_add] at z
    exact z

theorem join (B C : List (Box d)) (y : Point d) :
    tally (B ++ C) y = tally B y + tally C y := by simp [tally]

def fillOut (H : Fan d) := Active.Wheel.fill (fun y => 2 - tally (deck H) y)

theorem finish (H : Fan d) (v : Admits H) :
    Double (deck H ++ fillOut H) := by
  intro y
  rw [join,fillOut,Active.Wheel.tally_fill,Nat.add_sub_of_le ((admissible H).mp v y)]

theorem extend_iff (H : Fan d) :
    (∃ R, Double (deck H ++ R)) ↔ Admits H := by
  constructor
  · rintro ⟨R,t⟩
    apply (admissible H).mpr
    intro y
    have a := t y
    rw [join] at a
    omega
  · exact fun v => ⟨_,finish H v⟩

end Ternary.Yellowleg
