import Ternary.KoelReceipt

/-! Place a record on each star boundary and keep the actual row parities. -/
namespace Ternary.Leafbird
open Lower Chart
set_option maxHeartbeats 2940000
set_option maxRecDepth 4096

open Poliolimnas Greylag
open Bluebill
open Koel
abbrev Strip := Cut → Nat
abbrev Votes := Ltr → Nat
abbrev Plate := Cut → Cut → Nat

def lit (v : Nat) := if v=0 then 0 else 1
def useCount (x : Strip) := tri fun i => lit (x (some i))
def half (x : Strip) := Greylag.four x / 2
def record (x : Strip) (a b : Votes) : Note := ⟨tri a,tri b,useCount x,half x⟩
def Alloc (x : Strip) (a b : Votes) := ∀ i, a i+b i+lit (x (some i))=1

def turn (q : Plate) : Plate := fun a b => q b a
def interior (q : Plate) : Mat := fun i j => q (some i) (some j)
def mass (q : Plate) := Greylag.four (fun i => Greylag.four (q i))
def rate (q : Plate) := mass q / 4

structure Rules (q : Plate) : Prop where
  horizontal : ∀ i, Greylag.four (q i)%2=0
  vertical : ∀ i, Greylag.four (turn q i)%2=0
  exact_rate : mass q=4*rate q

theorem mass_turn (q : Plate) : mass (turn q)=mass q := by
  simp only [turn,mass,Greylag.four];omega

theorem rate_turn (q : Plate) : rate (turn q)=rate q := by rw [rate,mass_turn];rfl

theorem turn_back (q : Plate) : turn (turn q)=q := rfl

theorem flip {q : Plate} (a : Rules q) : Rules (turn q) :=
  ⟨a.vertical,a.horizontal,by rw [mass_turn,rate_turn,a.exact_rate]⟩

theorem lit_le (a : Nat) : lit a≤a := by unfold lit;split <;> omega

theorem lit_bound (a : Nat) : lit a≤1 := by unfold lit;split <;> decide

theorem split_row (x : Strip) (h : Greylag.four x%2=0) :
    tri (fun i => x (some i)) + x none = 2*half x := by
  simp only [half,tri,Greylag.four] at *;omega

theorem noted {x : Strip} {a b : Votes} (r : Alloc x a b)
    (e : Greylag.four x%2=0) : ValidNote (x none) (record x a b) := by
  have l := split_row _ e
  have t := le3 (fun i => lit_le (x (some i)))
  unfold ValidNote record useCount
  dsimp only
  refine ⟨?_,by omega,?_⟩
  · have := r 0;have := r 1;have := r 2
    simp only [tri];omega
  intro c
  by_cases m : ∃ i, x (some i)≠0
  · obtain ⟨i,w⟩ := m
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
      simp only [tri,lit,ite_eq_right w] <;> omega
  have z (i : Ltr) : x (some i)=0 := Classical.byContradiction (fun n => m ⟨i,n⟩)
  simp only [tri,z] at l;omega

theorem boosted (x : Strip) (a b : Votes) (h : ∀ i, 2≤x (some i)) :
    Boost (record x a b) := by
  have := h 0;have := h 1;have := h 2
  have g (i : Ltr) : lit (x (some i))=1 := ite_eq_right (by have := h i;omega)
  constructor
  · change useCount x=3
    simp only [useCount,tri,g]
  change 3≤half x
  simp only [half,Greylag.four];omega

end Ternary.Leafbird
