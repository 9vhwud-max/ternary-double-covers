import Ternary.LongtailedCompare

/-! A seven-coordinate instance with four selected centres. -/
namespace Ternary.Woodnymph
open Cycle Lift
set_option maxHeartbeats 6540000
set_option maxRecDepth 6546

open Maskedowl Harlequin Stumpbill Queenbird Stripehead Wrenlet Rubythroat

/-- A small instance, using one coordinate per internal node. -/
def twig : Pack 1 := node 0 1 seed
def branch : Pack 3 := node 1 1 twig
def small_tree : Pack 7 := node 2 1 branch

theorem tiny {d h : Nat} {P : Pack d}
    (g : Valid P ∧ strict P h ∧ slope P h ∧ safe P h) :
    Valid (node h 1 P) ∧ strict (node h 1 P) (h+1) ∧
    slope (node h 1 P) (h+1) ∧ safe (node h 1 P) (h+1) :=
  ⟨valid_node _ _ _ g.1, strict_node g.2.1 _, slope_node g.2.1 g.2.2.1 _,
    safe_node g.2.1 g.2.2.1 g.2.2.2 _⟩

theorem ready : Valid small_tree ∧ safe small_tree 3 := by
  have e := tiny (h:=0) (P:=seed)
    ⟨valid_seed,Stumpbill.start.1,Stumpbill.start.2,safe_seed⟩
  have g := tiny (tiny e)
  exact ⟨g.1,g.2.2.2⟩

def four := part (part small_tree.keys (fun x => small_tree.fst x % 8) 4)
  (fun x => small_tree.snd x % 4) 2

theorem counts : four.length = 4 ∧ total small_tree four = 16 := by
  decide +kernel

end Ternary.Woodnymph
