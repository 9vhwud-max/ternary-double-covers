import Ternary.SpoonbillCap

/-! The exact downward family of light panels. -/
namespace Ternary.Spoonbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl Razorbill
variable {α : Type} {S : Tile α → Prop} {D : Base α} {T : α → α → Bool} {J K : Mask α}
variable {a b c d e i j k l : α} {u v w : Tile α}

open Quetzal

/-- Sets of axes determine all simultaneous local cap questions. -/
def Calm (L : List (Tile α)) (P : α → Prop) :=
  ∀ x, (∀ i, Ink x i → P i) → (sectionAt L x).length ≤ 2

theorem calm_iff (L : List (Tile α)) (P : α → Prop) :
    Calm L P ↔ Light (deck P L) := by
  constructor
  · intro h y
    rw [deck_count]
    apply h
    intro i hi
    by_cases p : P i
    · exact p
    exact False.elim (hi (by simp [extend,p]))
  · intro h x g
    have e : extend P (view P x) = x := by
      funext i
      by_cases p : P i
      · simp [extend,p,view]
      have k : x i = none := by
        by_cases k : x i = none
        · exact k
        · exact False.elim (p (g i k))
      simp [extend,p,k]
    have m := h (view P x)
    rw [deck_count,e] at m
    exact m

/-- Realizations need not be simple and need not have a cap, even locally. -/
structure Realizes (L : List (Tile α)) (T : α → α → Bool) : Prop where
  ends : ∀ b, endpt b ∈ L
  even : EvenGrid L
  row : ∀ i, ray T i ∈ L
  diag : ∀ i, T i i = false

variable {L : List (Tile α)} {P : α → Prop}

theorem Realizes.project (f : Realizes L T) (P : α → Prop) :
    Realizes (deck P L) (part T P) := by
  exact ⟨deck_ends f.ends _,deck_even f.even _,deck_row f.row _, fun i => f.diag i.val⟩

theorem Realizes.rows (f : Realizes L T) (p : Light L) [Nonempty α] :
    Rows (fun w => w ∈ L) T := ⟨p.frame f.even f.ends,f.row,f.diag⟩

theorem Realizes.necessary (f : Realizes L T) (p : Calm L P) : Safe T P := by
  intro a b c d e ha hb hc hd he g
  letI : Nonempty (Inside P) := ⟨⟨a,ha⟩⟩
  have q := (f.project P).rows ((calm_iff L P).mp p)
  have v : Bow (part T P) ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩ ⟨e,he⟩ := by
    exact ⟨⟨g.first.ab,g.first.bc,g.first.ca⟩,⟨g.last.ab,g.last.bc,g.last.ca⟩,
      fun u => g.bd (congrArg Subtype.val u),fun u => g.be (congrArg Subtype.val u),
      fun u => g.cd (congrArg Subtype.val u),fun u => g.ce (congrArg Subtype.val u)⟩
  exact q.no_bow v

theorem standard (D : Base α) (h : Tournament T) : Realizes (liftList D T) T :=
  ⟨ends D T, even D T, contains_rows D T, h.diag⟩

theorem exact_support [Nonempty α] (D : Base α) (h : Tournament T) (P : α → Prop) :
    Calm (liftList D T) P ↔ Safe T P :=
  ⟨(standard D h).necessary,fun s _ g => cap D h (s.restrict g)⟩

theorem Realizes.minimal [Nonempty α] (f : Realizes L T) (D : Base α) (h : Tournament T)
    (p : Calm L P) : Calm (liftList D T) P :=
  (exact_support D h P).mpr (f.necessary p)

end Ternary.Spoonbill
