import Ternary.IbisHeadVary

/-! Combining an independent list with a fixed layer. -/
namespace Ternary.IbisHead
open Cycle Lift
set_option maxHeartbeats 10810000
set_option maxRecDepth 10816

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open TraceShell (grow)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3} {t : Fin n}
variable {A B C D : List (Pt n)} {F G X Y Z : Pt n → Bool}
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
theorem free {s : Pt n → Fin 3} (q : ∀ x, s x≠a) (v : Free Even B)
    {D : List (Pt (n+1))} (t : Free Even D)
    (k : ∀ F : Set n, Null D (IbisCarry.send a F)) :
    Free Even (B.map (vary s)++D) := by
  induction B with
  | nil => exact t
  | cons x B ih =>
    obtain ⟨⟨f,p,m,z⟩,v⟩ := v
    exact ⟨⟨_,IbisCarry.even a p,(IbisCarry.other (q x) f x).trans m,
      TraceLone.append (back q z) (k f)⟩,ih v⟩

theorem pure (a : Fin 3) (p : Free Even C) : Free Even (C.map (grow a)) := by
  obtain ⟨b,k⟩ := (show ∀ a : Fin 3, ∃ b, a≠b by decide) a
  have e := free (s:=fun _ => a) (fun _ => k) p (D:=[]) True.intro
    (by intro _ _ t; simp at t)
  rw [List.append_nil] at e
  exact e

theorem both {s : Pt n → Fin 3} (q : ∀ x, s x≠a) (v : Free Even B) (p : Free Even C) :
    Free Even (B.map (vary s)++C.map (grow a)) :=
  free q v (pure a p) (fun F => blank a F C)

end Ternary.IbisHead
