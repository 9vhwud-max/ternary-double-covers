import Ternary.ThornTails

/-! Verified intermediate lists for the six width cases. -/
namespace Ternary.Thorn
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

/-- The words in the index store only intermediate lists, not the
answers. Their exact equality to the primary enumeration is checked
independently of the obstruction test. Five bits per count, low first. -/
def recover (x : Nat) : Counts :=
  ⟨(x >>> 0)%32,(x >>> 5)%32,(x >>> 10)%32,(x >>> 15)%32,(x >>> 20)%32,(x >>> 25)%32⟩

def expand (x : Nat) : Slot :=
  ⟨recover x,(x >>> 30)%32,(x >>> 35)%32,(x >>> 40)%32,(x >>> 45)%32⟩

def block (n x : Nat) := (List.range n).map fun i => recover (x >>> (30*i))
def packet (n x : Nat) := (List.range n).map fun i => expand (x >>> (50*i))

def Clean (l : List Slot) : Prop := ∀ s ∈ l, counter s = false

theorem clean {l : List Slot} (t : l.any counter = false) : Clean l := by
  intro s e
  cases h : counter s with
  | false => rfl
  | true =>
    have a := List.any_eq_true.mpr (show ∃ y ∈ l, counter y = true from ⟨s,e,h⟩)
    exact False.elim (by rw [t] at a; contradiction)

theorem merge {a b : List Slot} (x : Clean a) (y : Clean b) : Clean (a++b) := by
  intro s e
  exact (List.mem_append.mp e).elim (x s) (y s)

def Done (n : Nat) (l : List Counts) : Prop :=
  Clean (l.flatMap fun x => scanRanks x n)

theorem combine_done {n : Nat} {a b : List Counts} (x : Done n a) (y : Done n b) :
    Done n (a++b) := by
  unfold Done
  rw [List.flatMap_append]
  exact merge x y

theorem consume {n : Nat} {l : List Counts} {r : List Slot}
    (e : (l.flatMap fun x => scanRanks x n) = r) (t : Clean r) : Done n l := by
  unfold Done
  rwa [e]

end Ternary.Thorn
