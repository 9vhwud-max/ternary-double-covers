import Ternary.OakThird

/-! Three valid prices for an unbounded family of modular four-axis tables. -/
namespace Ternary.Oak
open Lower Chart Joint Support Xylem Wren Mallow Nettle
open Active (Modular)
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

private theorem strips {a b c t z : Nat} (h : limits a b c t z) (loss : ¬offers a b c t) :
    strip a b = true := by
  obtain ⟨_,e,d,f,g⟩ := h
  unfold offers at loss
  have u : 13*a+11*b ≤ 93 := by omega
  clear loss f g
  have low : a=0 ∨ a=2 ∨ a=4 ∨ a=6 := by omega
  rcases low with rfl|rfl|rfl|rfl
  · have hb : b=3 ∨ b=5 ∨ b=7 := by omega
    rcases hb with rfl|rfl|rfl
    · exact run_0_3
    · exact run_0_5
    · exact run_0_7
  · have hb : b=0 ∨ b=2 ∨ b=4 ∨ b=6 := by omega
    rcases hb with rfl|rfl|rfl|rfl
    · exact run_2_0
    · exact run_2_2
    · exact run_2_4
    · exact run_2_6
  · have hb : b=1 ∨ b=3 := by omega
    rcases hb with rfl|rfl
    · exact run_4_1
    · exact run_4_3
  · have hb : b=0 := by omega
    subst b
    exact run_6_0

theorem prices : ∀ L : List (Box 4), Modular L →
    offers (c40 (table L)) (c41 (table L)) (c42 (table L)) (c43 (table L)) := by
  apply orderedEnough (fun x => offers (c40 x) (c41 x) (c42 x) (c43 x))
  · intro x high
    simp only [offers,P0] at *
    omega
  · intro L h ord
    apply Classical.byContradiction
    intro loss
    have bounds := layers h
    have run := strips bounds loss
    have ok := from_strip bounds loss run
    exact look_use (X:=table L) ok ord
      (test4 h) (ones h) (meets_ok h)
  all_goals
    intro x p
    simp only [offers,swap0,swap1,swap2,c40,c41,c42,c43,P0] at p ⊢
    omega

def cost : Nat → Nat
  | 0 => 127
  | 1 => 126
  | 2 => 96
  | 3 => 36
  | _ => 0

theorem fee4 (L : List (Box 4)) (h : Modular L) :
    1302 ≤ total L (fun b => cost (pairs b)) := by
  have p := (prices L h).1
  rw [rank_table L cost]
  simp only [cost,P0] at p ⊢
  omega

end Ternary.Oak
