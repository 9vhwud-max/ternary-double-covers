import Ternary.Lift

/-! A list model for arbitrary permutations of the axes. -/
namespace Ternary.Rustywing
open Cycle Lift
set_option maxHeartbeats 6550000
set_option maxRecDepth 6556

variable {d : Nat}

abbrev Hue := Fin 3
abbrev Tile := List Side
abbrev Pt := List Hue

def unpack {α : Type} : {d : Nat} → Word α d → List α
  | 0, _ => []
  | _+1, w => w.1 :: unpack w.2

def rows (L : List (Box d)) : List Tile := L.map unpack

def inc : Tile → Pt → Nat
  | [],[] => 1
  | b::B,x::X => b.hit x * inc B X
  | _,_ => 0

def sumAt (L : List Tile) (x : Pt) := (L.map fun b => inc b x).sum

def Exact (d : Nat) (L : List Tile) :=
  (∀ b ∈ L, b.length = d) ∧ ∀ x : Pt, x.length = d → sumAt L x = 2

/-- Invariance counts occurrences, not just distinct words. -/
def Symmetric (L : List Tile) :=
  ∀ b c : Tile, (∀ t, b.count t = c.count t) → L.count b = L.count c

theorem length {α : Type} (w : Word α d) : (unpack w).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [unpack,List.length_cons,ih]

theorem decode {α : Type} (x : List α) (e : x.length = d) :
    ∃ w : Word α d, unpack w = x := by
  subst d
  induction x with
  | nil => exact ⟨(),rfl⟩
  | cons a x ih =>
    obtain ⟨w,k⟩ := ih
    exact ⟨(a,w),congrArg (List.cons a) k⟩

theorem point (b : Box d) (x : Point d) :
    inc (unpack b) (unpack x) = hit b x := by
  induction d with
  | zero => rfl
  | succ d ih => rw [unpack,unpack,inc,hit,ih]

theorem of_cover {L : List (Box d)} (h : Double L) : Exact d (rows L) := by
  constructor
  · intro b k
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp k
    exact length c
  intro x e
  obtain ⟨w,rfl⟩ := decode x e
  have q := h w
  unfold sumAt rows
  simp only [List.map_map,Function.comp_def,point]
  exact q

theorem count_rows (L : List (Box d)) : (rows L).length = L.length :=
  List.length_map _

end Ternary.Rustywing
