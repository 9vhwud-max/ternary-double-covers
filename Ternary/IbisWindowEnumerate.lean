import Ternary.IbisSettleRead

/-! All windows organized by their first symbol. -/
namespace Ternary.IbisWindow
open Cycle Lift
set_option maxHeartbeats 10880000
set_option maxRecDepth 10886

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open TraceShell (grow)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3} {t : Fin n}
variable {A B C D : List (Pt n)} {F G X Y Z : Pt n → Bool}
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
variable {P : Set (n+1)}
open IbisLift (part)
open IbisPrice (full)
open IbisThree (trace spread)
open IbisSlice (comp)
open IbisWide (E O wt)
open IbisSettle (Win read oddStars)
def push (a : Option (Fin 3)) (w : Win n) : Win (n+1) := (a,w)

def front (a : Option (Fin 3)) (B : List (Win n)) : List (Win (n+1)) :=
  B.map (push a)

def windows : (n : Nat) → List (Win n)
  | 0 => [()]
  | n+1 => front (some 0) (windows n) ++ front (some 1) (windows n) ++
           front (some 2) (windows n) ++ front none (windows n)

theorem length (n : Nat) : (windows n).length=4^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [windows,front,List.length_append,List.length_map,ih,Nat.pow_succ]
    omega

theorem all (w : Win n) : w∈windows n := by
  induction n with
  | zero => cases w; exact List.mem_singleton.mpr rfl
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    have t (c : Option (Fin 3)) : push c w∈front c (windows n) :=
      List.mem_map.mpr ⟨_,ih w,rfl⟩
    change push a w∈windows (n+1)
    rw [windows,List.mem_append,List.mem_append,List.mem_append]
    cases a with
    | none => exact Or.inr (t none)
    | some i =>
      rcases (show ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 by decide) i with rfl|rfl|rfl
      · exact Or.inl (Or.inl (Or.inl (t _)))
      · exact Or.inl (Or.inl (Or.inr (t _)))
      exact Or.inl (Or.inr (t _))

end Ternary.IbisWindow
