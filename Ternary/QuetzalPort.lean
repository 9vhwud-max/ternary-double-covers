import Ternary.QuetzalCoherence

/-! A prescribed pair of test points with displayed support. -/
namespace Ternary.Quetzal
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α : Type} {T : α → α → Bool} {L : List (Tile α)}
variable {a b c d e i j k l : α} {u v w : Tile α}

def Away (a b c d e i : α) : Prop :=
  i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d ∧ i ≠ e

def Free (a b c d e : α) (w : Tile α) : Prop :=
  ∀ i, Away a b c d e i → w i ≠ none

/-- The five bits are the *complements* of the point being tested. -/
structure Port (a b c d e : α) (s B C D E : Bool) (p : Tile α) : Prop where
  pa : p a = some (!s)
  pb : p b = some (!B)
  pc : p c = some (!C)
  pd : p d = some (!D)
  pe : p e = some (!E)
  off : ∀ i, Away a b c d e i → p i = none

variable {s B C D E : Bool} {p : Tile α}

theorem miss {x : Option Bool} {t : Bool} (v : Allows x t) : x ≠ some (!t) := by
  rcases v with g|g <;> rw [g] <;> cases t <;> decide

theorem Port.hits (q : Port a b c d e s B C D E p)
    (free : Free a b c d e w) (u : Allows (w a) s)
    (v : Allows (w b) B) (x : Allows (w c) C)
    (y : Allows (w d) D) (z : Allows (w e) E) : Meets w p := by
  intro i
  by_cases f : i = a
  · rw [f,q.pa]; exact miss u
  by_cases g : i = b
  · rw [g,q.pb]; exact miss v
  by_cases h : i = c
  · rw [h,q.pc]; exact miss x
  by_cases j : i = d
  · rw [j,q.pd]; exact miss y
  by_cases k : i = e
  · rw [k,q.pe]; exact miss z
  have r : Away a b c d e i := ⟨f,g,h,j,k⟩
  rw [q.off i r]; exact free i r

theorem Port.support (q : Port a b c d e s B C D E p) (i : α) :
    p i ≠ none ↔ i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e := by
  constructor
  · intro hi
    by_cases f : i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e
    · exact f
    simp only [not_or] at f
    exact False.elim (hi (q.off i f))
  · rintro (g|g|g|g|g)
    · simp [g,q.pa]
    · simp [g,q.pb]
    · simp [g,q.pc]
    · simp [g,q.pd]
    · simp [g,q.pe]

noncomputable def trial (a b c d e : α) (s B C D E : Bool) : Tile α :=
  fun i => if i = a then some (!s)
    else if i = b then some (!B)
    else if i = c then some (!C)
    else if i = d then some (!D)
    else if i = e then some (!E) else none

theorem Data.test (h : Data L T) (g : Bow T a b c d e) (s B C D E : Bool) :
    Port a b c d e s B C D E (trial a b c d e s B C D E) := by
  constructor
  · simp [trial]
  · simp [trial,Ne.symm (h.diff g.first.ab)]
  · simp [trial,h.diff g.first.ca,Ne.symm (h.diff g.first.bc)]
  · simp [trial,Ne.symm (h.diff g.last.ab),Ne.symm g.bd,Ne.symm g.cd]
  · simp [trial,h.diff g.last.ca,Ne.symm g.be,Ne.symm g.ce,Ne.symm (h.diff g.last.bc)]
  · rintro i ⟨f,j,k,l,m⟩
    simp [trial,f,j,k,l,m]

theorem trial_other (a b c d e : α) (B C D E s t : Bool) (g : i ≠ a) :
    trial a b c d e s B C D E i = trial a b c d e t B C D E i := by simp [trial,g]

end Ternary.Quetzal
