import Ternary.AmberwingTips

/-! Flat boxes and the binary faces. -/
namespace Ternary.Greenbrow
open Cycle Lift
set_option maxHeartbeats 6570000
set_option maxRecDepth 6576

open Rustywing Amberwing
variable {d : Nat} {b : Tile}

def Safe (d : Nat) (b : Tile) := 2*faces b ≤ 4+2^d*corners b

theorem repeat_pair (a : Hue) (d : Nat) :
    faces (List.replicate d (.omitOne a)) = 2^d+2 ∧
    2 ≤ corners (List.replicate d (.omitOne a)) := by
  have u (i : Hue) :
      product (edge i) (List.replicate d (.omitOne a)) =
        (if a=i then 2 else 1)^d := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [List.replicate_succ,product,face_pair,ih,Nat.pow_succ,Nat.mul_comm]
  rcases hues a with rfl|rfl|rfl <;>
    simp [faces,corners,tri,u,tip_constant,Side.hit] <;> omega

theorem small_flat {a : Hue} (q : ∀ s∈b, tag s=a)
    (h : 0 < ones b a) : faces b ≤ 2 := by
  have z : product (edge a) b = 0 := by rw [face,ite_eq_right (Nat.ne_of_gt h)]
  have w (i : Hue) (f : i≠a) : product (edge i) b ≤ 1 := by
    rw [face,empty_tag q f]
    split <;> decide
  have j := w 0
  have k := w 1
  have m := w 2
  simp only [faces,tri]
  rcases hues a with rfl|rfl|rfl <;>
    grind

theorem flat_safe (q : Canonical b) : Safe b.length b := by
  obtain ⟨a,h⟩ := q
  unfold Safe
  by_cases y : 0 < ones b a
  · have m := small_flat h y
    omega
  have p : ∀ t∈b, t = Side.omitOne a := by
    intro t v
    have e := h t v
    cases t with
    | one j =>
      change j=a at e
      subst j
      exact False.elim (y (List.count_pos_iff.mpr v))
    | omitOne j =>
      change j=a at e
      rw [e]
  have r := List.eq_replicate_of_mem p
  obtain ⟨u,k⟩ := repeat_pair a b.length
  rw [←r] at u k
  have w := Nat.mul_le_mul_left (2^b.length) k
  omega

end Ternary.Greenbrow
