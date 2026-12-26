import Ternary.QuetzalRing

/-! An explicit thirteen-occurrence list with all 243 points checked. -/
namespace Ternary.Quetzal
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α : Type} {T : α → α → Bool} {L : List (Tile α)}
variable {a b c d e i j k l : α} {u v w : Tile α}

/-- A completely explicit regular example, using the cyclic order 0,...,4. -/
abbrev Cell := Tile (Fin 5)

def pt (a b c d e : Option Bool) : Cell := fun i =>
  if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else e

def low : Option Bool := some false
def high : Option Bool := some true

def sample : List Cell :=
  [endpt false,endpt true,
   pt none high high low low,
   pt low none high high low,
   pt low low none high high,
   pt high low low none high,
   pt high high low low none,
   pt none none low none high,
   pt none high none none low,
   pt none low none high none,
   pt high none none low none,
   pt low none high none none,
   pt none none none none none]

def cyclic (i j : Fin 5) : Bool :=
  let v := (j.val + 5 - i.val) % 5
  v == 1 || v == 2

def letters : List (Option Bool) := [none,low,high]

def cells : List Cell :=
  letters.flatMap fun a => letters.flatMap fun b =>
    letters.flatMap fun c => letters.flatMap fun d =>
      letters.map fun e => pt a b c d e

theorem letters_full (x : Option Bool) : x ∈ letters := by
  cases x with
  | none => decide
  | some b => cases b <;> decide

theorem pt_eta (p : Cell) : pt (p 0) (p 1) (p 2) (p 3) (p 4) = p := by
  funext i
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem cells_all (p : Cell) : p ∈ cells := by
  unfold cells
  exact List.mem_flatMap.mpr ⟨_,letters_full (p 0),
    List.mem_flatMap.mpr ⟨_,letters_full (p 1),
      List.mem_flatMap.mpr ⟨_,letters_full (p 2),
        List.mem_flatMap.mpr ⟨_,letters_full (p 3),
          List.mem_map.mpr ⟨_,letters_full (p 4),pt_eta p⟩⟩⟩⟩⟩

def takes (p w : Cell) : Bool :=
  decide (w 0 ≠ p 0 ∧ w 1 ≠ p 1 ∧ w 2 ≠ p 2 ∧ w 3 ≠ p 3 ∧ w 4 ≠ p 4)

def depth (p : Cell) := (sample.filter (takes p)).length

def full (p : Cell) := decide
  (p 0 ≠ none ∧ p 1 ≠ none ∧ p 2 ≠ none ∧ p 3 ≠ none ∧ p 4 ≠ none)

def excess : List Cell := cells.filter fun p => decide (4 ≤ depth p)

def sane (p : Cell) : Bool :=
  decide (depth p % 2 = 0) && (decide (depth p ≤ 2) || full p)

theorem depth_eq (p : Cell) : depth p = (sectionAt sample p).length := by
  have q : takes p = fun w => decide (Meets w p) := by
    funext w
    apply Bool.eq_iff_iff.mpr
    simp only [takes,decide_eq_true_eq]
    constructor
    · rintro ⟨a,b,c,d,e⟩ i
      have g : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases g with rfl|rfl|rfl|rfl|rfl <;> assumption
    · exact fun h => ⟨h 0,h 1,h 2,h 3,h 4⟩
  simp [depth,sectionAt,q]

theorem incidence : cells.all sane = true ∧ excess.length = 10 := by
  decide +kernel

theorem sane_all (p : Cell) : (sectionAt sample p).length % 2 = 0 ∧
    ((sectionAt sample p).length ≤ 2 ∨ ∀ i, p i ≠ none) := by
  have s := List.all_eq_true.mp incidence.1 p (cells_all p)
  simp only [sane,full, Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,depth_eq] at s
  refine ⟨s.1,s.2.imp_right ?_⟩
  rintro ⟨a,b,c,d,e⟩ i
  have g : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases g with rfl|rfl|rfl|rfl|rfl <;> assumption

end Ternary.Quetzal
