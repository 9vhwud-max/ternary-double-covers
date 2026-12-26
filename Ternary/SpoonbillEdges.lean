import Ternary.SpoonbillShape

/-! Parity of the edges between overlapping odd sets. -/
namespace Ternary.Spoonbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl Razorbill
variable {α : Type} {S : Tile α → Prop} {D : Base α} {T : α → α → Bool} {J K : Mask α}
variable {a b c d e i j k l : α} {u v w : Tile α}

theorem orth_sym (D : Base α) (J K : Mask α) : orth D J K = orth D K J :=
  parity_congr D.axes (fun _ _ => Bool.and_comm _ _)

theorem orth_plus (D : Base α) (J K L : Mask α) :
    orth D J (plusMask K L) = Bool.xor (orth D J K) (orth D J L) := by
  unfold orth
  rw [← parity_xor]
  apply parity_congr
  intro i _
  unfold plusMask
  cases J i <;> simp

theorem orth_one (D : Base α) (J : Mask α) (a : α) : orth D J (dot a) = J a :=
  parity_at D.nd (D.full _) J

theorem odd_pair (h : Tournament T) (m : bit D J = true) (n : bit D K = true) :
    Bool.xor (orth D K (flow D T J)) (orth D J (flow D T K)) = !orth D J K := by
  have v : orth D K (flow D T J) = orth D J (back D T K) := adjoint D T J K
  have e : plusMask (back D T K) (flow D T K) = plusMask (fun _ => true) K := by
    funext i
    unfold plusMask
    rw [h.reverse,n]
  have g : orth D J (fun _ => true) = true := by simpa [orth,bit] using m
  rw [v,← orth_plus,e,orth_plus,g]
  cases orth D J K <;> rfl

theorem three_meet (s : Kind T K true) (m : K a = true) : ∃ d e, Round T K a d e := by
  cases s with
  | @three i j k r p =>
    rcases p a m with rfl|rfl|rfl
    · exact ⟨_,_,r⟩
    · exact ⟨_,_,r.turn⟩
    · exact ⟨_,_,r.turn.turn⟩

variable {P : α → Prop}

theorem crossing (u : ∀ i, J i = true → P i) (v : ∀ i, K i = true → P i)
    (s : Safe T P) (r : Round T J a b c) (t : Kind T K true)
    (x : K a = true) (y : K b = false) (z : K c = false) : False := by
  obtain ⟨d,e,g⟩ := three_meet t x
  have p {i j : α} (h : K i = false) (m : K j = true) : i ≠ j := by
    intro eq; rw [eq,m] at h; contradiction
  exact s (u _ r.left) (u _ r.mid) (u _ r.right) (v _ g.mid) (v _ g.right)
    ⟨r.toTri,g.toTri,p y g.mid,p y g.right,p z g.mid,p z g.right⟩

end Ternary.Spoonbill
