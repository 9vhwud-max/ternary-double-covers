import Ternary.WindhoverScore

/-! Counting canonical occurrences without coordinate symmetry. -/
namespace Ternary.Moonlark
open Cycle Lift
set_option maxHeartbeats 6830000
set_option maxRecDepth 6836

open Rustywing Amberwing Sandwing Windhover
variable {d k : Nat} {x y : Pt} {g : Hue → Pt → Nat}

abbrev Table := Hue → Pt → Nat

/-- Values depend only on the set of matches to the indicated letter. -/
def Tracks (d : Nat) (g : Table) :=
  ∀ (a : Hue) (x y : Pt), x.length=d → y.length=d →
    paint a x = paint a y → g a x = g a y

structure Layer (d k : Nat) (g : Table) : Prop where
  track : Tracks d g
  cover : ∀ x : Pt, x.length=d → tri (fun a => g a x) = k

def lookup (L : List Tile) : Table := fun a x => L.count (paint a x)

theorem from_flat {L : List Tile} (t : 1 ≤ d) (u : ∀ b∈L, Canonical b)
    (p : ∀ x : Pt, x.length=d → sumAt L x = k) : Layer d k (lookup L) := by
  refine ⟨?_,?_⟩
  · intro a x y _ _ e
    simp only [lookup,e]
  intro x e
  unfold lookup
  rw [←all_tests,←p x e]
  clear p
  have m : 1≤x.length := by omega
  induction L with
  | nil => rfl
  | cons b L ih =>
    have a := tests_le m b
    have j : tests x b = inc b x := by
      by_cases v : tests x b < inc b x
      · exact ((actual v).2 (u b (by simp))).elim
      omega
    rw [List.map_cons,List.sum_cons,j,at_cons,ih (fun c k => u c (List.mem_cons_of_mem _ k))]

def other (a : Hue) : Hue := if a=0 then 1 else 0

theorem different (a : Hue) : other a≠a := by revert a; decide

def diag (g : Table) : Table := fun a x => g a (a::x)
def off (g : Table) : Table := fun a x => g a (other a::x)

theorem outside_value (v : Tracks (d+1) g) (m : x.length=d) {a i : Hue} (q : i≠a) :
    g a (i::x) = off g a x := by
  apply v a _ _ (by simp [m]) (by simp [m])
  simp [paint,paintSide,q,different]

theorem head_value (v : Tracks (d+1) g) (m : x.length=d) (a i : Hue) :
    g a (i::x) = if i=a then diag g a x else off g a x := by
  split
  · subst i; rfl
  · rename_i e; exact outside_value v m e

end Ternary.Moonlark
