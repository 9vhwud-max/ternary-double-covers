import Ternary.FruitcrowOverlap

/-! Separated physical supports need at least eight signals. -/
namespace Ternary.Fruitcrow
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow
variable {P : List (Box 3)} {V : List (List (Box 3))}

def reads : {d : Nat} → Pattern d → Window d → Prop
  | 0, _, _ => True
  | d+1, s, w => s.1=w.1.isSome ∧ reads (d:=d) s.2 w.2

theorem on_path {f : Signal d} (h : ∀ w, 1≤f w) (z : Pattern d)
    (p : sumAt z f≤sizeAt z) {w} (a : reads z w) : f w=1 := by
  induction d with
  | zero =>
    cases w
    exact Nat.le_antisymm p (h ())
  | succ d ih =>
    obtain ⟨u,w⟩ := w
    have v (u : Cut) : sizeAt z.2≤sumAt z.2 (cut f u) := by
      have q := sum_mono z.2 (f:=fun _ => 1) (g:=cut f u) (fun w => h (u,w))
      rwa [sum_unit,Nat.mul_one] at q
    have b : z.1=u.isSome := a.1
    have y : reads z.2 w := a.2
    apply ih (f:=cut f u) (fun w => h (u,w)) z.2 _ y
    rw [sumAt,sizeAt,b] at p
    cases u with
    | none => exact p
    | some t =>
      simp only [Option.isSome_some,ite_true] at p
      have := v (some 0);have := v (some 1);have := v (some 2)
      rcases show t=0 ∨ t=1 ∨ t=2 by omega with rfl|rfl|rfl <;> omega

theorem separate_eight (h : Filled V)
    (d : ∀ a b c, total V (fun C => surface C a b c)≤1) : 8≤V.length := by
  apply Nat.le_of_not_gt;intro n
  obtain ⟨a,b,c,k⟩ := overlap7 h (by omega)
  have := d a b c;omega

theorem odd_three (h : Drongo.WholeCube V) (n : V.length≤7) :
    ∃ a b c, 3≤total V (fun C => surface C a b c) := by
  obtain ⟨a,b,c,k⟩ := overlap7 (exclusive_or h) n
  have e : total V (fun C => surface C a b c)%2=1 :=
    congrFun h.2 (some a,some b,some c,())
  exact ⟨a,b,c,by omega⟩

end Ternary.Fruitcrow
