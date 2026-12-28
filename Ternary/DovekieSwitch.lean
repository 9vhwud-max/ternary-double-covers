import Ternary.TattlerMaximum

/-! Leave one arbitrary slot out of the order and pass a test to that slot. -/
namespace Ternary.Dovekie
open Lower Chart
set_option maxHeartbeats 2620000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Bulbul DawnMix
open scoped Classical
variable {d : Nat} {A M : List (Box (d+1))} {B P : List (Box (d+2))}
variable {T : Cut → Prop} {y : Cut} {w : Window d}

/-- The first slot is exceptional, and the following slots are ordered. -/
def Ordered (A : List (Box (d+1))) := ∀ b∈A, Stair b.2
def Wide (A : List (Box (d+1))) := ∀ b∈A, AllPair b.2

def paidAt {j : Nat} (L U : List (Box j)) (x : Window j) :=
  0<hits L x ∨ 1≤bit L x + hits U x

/-- Ineligible tests have a point in the ordered part and one of
the specified probes in the exceptional slot. -/
def Covers (A M : List (Box (d+1))) (T : Cut → Prop) :=
  ∀ (y : Cut) (w : Window d), (0<Fulmar.stars w ∨ ¬T y) → paidAt A M (y,w)

def swap {α : Type} (b : Word α (d+2)) : Word α (d+2) :=
  (b.2.1,b.1,b.2.2)

def turn (B : List (Box (d+2))) := B.map swap
def branch (u : Cut) (B : List (Box (d+2))) := crop u (turn B)

theorem exchange (B : List (Box (d+2))) (u v : Cut) (w : Window d) :
    total (turn B) (vol (d:=d+2) (u,v,w)) =
      total B (vol (d:=d+2) (v,u,w)) ∧
    hits (turn B) (u,v,w)=hits B (v,u,w) := by
  have z (b : Box (d+2)) :
      vol (d:=d+2) (u,v,w) (swap b)=vol (d:=d+2) (v,u,w) b := by
    change overlap u b.2.1*(overlap v b.1*vol w b.2.2) =
      overlap v b.1*(overlap u b.2.1*vol w b.2.2)
    exact Nat.mul_left_comm _ _ _
  have y (b : Box (d+2)) : mark (d:=d+2) (u,v,w) (swap b) =
      mark (d:=d+2) (v,u,w) b := by unfold mark;rw [z]
  induction B with
  | nil => exact ⟨rfl,rfl⟩
  | cons b B ih =>
    unfold hits at ih ⊢
    change total (swap b::turn B) _=_ ∧ total (swap b::turn B) _=_
    simp only [total_cons,z,y,ih.1,ih.2,and_self]

theorem swap_even (e : Even B) : Even (turn B) := by
  rintro ⟨u,v,w⟩
  rw [(exchange B u v w).1]
  exact e _

theorem take_even (e : Even B) (u : Cut) : Even (branch u B) :=
  even_crop (swap_even e) u

theorem swap_test (B P : List (Box (d+2))) (u v : Cut) (w : Window d) :
    paidAt (turn B) (turn P) (u,v,w) ↔ paidAt B P (v,u,w) := by
  unfold paidAt bit
  rw [(exchange B u v w).2,(exchange P u v w).2,(exchange B u v w).1]

end Ternary.Dovekie
