import Ternary.FrostbirdBook

/-! Multiplicity of a word of the correct label. -/
namespace Ternary.Frostbird
open Cycle Lift
set_option maxHeartbeats 6870000
set_option maxRecDepth 6876

open Rustywing Amberwing Sandwing Waterdove Moonlark Icewing Riverlark Firewing
variable {d k : Nat} {x y : Pt} {g : Table}

theorem add_const (B : Hue → Nat) (p : Nat) (ws : Weights) (a : Hue)
    (x : Pt) (e : x.length=ws.length) :
    formula (fun i => B i + p) ws a x = formula B ws a x + p := by
  induction ws generalizing x with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨u,v⟩ := w
    cases x with
    | nil => cases e
    | cons i x =>
      rw [formula,formula,ih x (Nat.succ.inj e)]
      omega

theorem own (B : Hue → Nat) (ws : Weights) (a : Hue)
    (x : Pt) (e : x.length=ws.length) :
    (rows (batch a (B a) ws)).count (paint a x) = formula B ws a x := by
  induction ws generalizing B x with
  | nil =>
    have k : x=[] := List.eq_nil_of_length_eq_zero e
    subst x
    change (List.map (fun _ : Unit => ([] : Tile)) (List.replicate (B a) ())).count [] = B a
    simp
  | cons w ws ih =>
    obtain ⟨u,v⟩ := w
    cases x with
    | nil => cases e
    | cons i x =>
      have f := Nat.succ.inj e
      have j : (rows (batch a (B a+u) ws)).count (paint a x) = formula B ws a x+u :=
        (ih (fun b => B b+u) x f).trans (add_const B u ws a x f)
      have k : (rows (batch a (B a+v) ws)).count (paint a x) = formula B ws a x+v :=
        (ih (fun b => B b+v) x f).trans (add_const B v ws a x f)
      rw [batch,show rows (front (.one a) (batch a (B a+u) ws) ++
          front (.omitOne a) (batch a (B a+v) ws)) =
          rows (front (.one a) (batch a (B a+u) ws)) ++
          rows (front (.omitOne a) (batch a (B a+v) ws)) by simp only [rows,List.map_append],
          show paint a (i::x)=paintSide a i::paint a x by rfl,
          List.count_append,above,above,j,k,formula]
      by_cases h : i=a <;> simp [paintSide,h]

end Ternary.Frostbird
