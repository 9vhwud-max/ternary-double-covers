import Ternary.SpoonbillEdges

/-! An odd intersection between sets of the same kind. -/
namespace Ternary.Spoonbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl Razorbill
variable {α : Type} {S : Tile α → Prop} {D : Base α} {T : α → α → Bool} {J K : Mask α}
variable {a b c d e i j k l : α} {u v w : Tile α}

variable {P : α → Prop}

theorem collision (q : Good D T J) (r : Good D T K) (s : Safe T P)
    (u : ∀ i, J i = true → P i) (v : ∀ i, K i = true → P i)
    {t : Bool} (f : Kind T J t) (g : Kind T K t) (o : orth D J K = true) : J = K := by
  rw [orth_sym] at o
  cases f with
  | one a p =>
    rw [p,orth_one] at o
    cases g with
    | one b h =>
      rw [h] at o
      have e : a = b := of_decide_eq_true o
      rw [p,h,e]
  | @three a b c w l =>
    have recJ := w.record q.table l
    rw [recJ,orth_plus,orth_plus,orth_one,orth_one,orth_one] at o
    have eq (x : K a = true) (y : K b = true) (z : K c = true) : J = K := by
      have k : Round T K a b c := ⟨w.toTri,x,y,z⟩
      exact recJ.trans (k.record r.table (r.only k)).symm
    cases x : K a <;> cases y : K b <;> cases z : K c <;> simp [x,y,z] at o
    · exact False.elim (crossing u v s w.turn.turn g z x y)
    · exact False.elim (crossing u v s w.turn g y z x)
    · exact False.elim (crossing u v s w g x y z)
    · exact eq x y z

end Ternary.Spoonbill
