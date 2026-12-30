import Ternary.BrushturkeyComponents

/-! The size-free thin clique theorem and its obstruction. -/
namespace Ternary.Brushturkey
open Lower Chart
set_option maxHeartbeats 5420000
set_option maxRecDepth 5426

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Rockthrush
open Pitohui
open Starchaser
open Moonbird
open Humminghawk
open Dawncaller
open Snowcap
open Ricebird
open Mannikin
open Goshawk
open Sparrowlark
open Rufouswing
open Potoobird
open Prinia

theorem thin_bound (h : Mixed A M) (y : Thin A) (s : Cliques A) :
    2^d+Greylag.live A ≤ A.length+M.length := by
  by_cases n : A=[]
  · subst A
    have q : Mixed ([] : List (List (Box d))).flatten M := h
    have g : Solid ([] : List (List (Box d))) := by simp [Solid]
    have a := full_count _ (all_paid q g)
    rw [mass_count,show total ([] : List (List (Box d))) CometCore.weight=0 from rfl,
      Nat.zero_add] at a
    have := Nat.le_of_mul_le_mul_left a (Nat.two_pow_pos d)
    simpa [Greylag.live] using this
  simpa [Greylag.live,n] using strict_bound h y s n

theorem nonclique (h : Mixed A M) (y : Thin A) (z : A.length+M.length<2^d+Greylag.live A) :
    ∃ C, Island A C ∧ ¬AllMeet C := by
  apply Classical.byContradiction;intro a
  have s : Cliques A := fun C k => Classical.byContradiction (fun p => a ⟨C,k,p⟩)
  exact Nat.not_le.mpr z (thin_bound h y s)

theorem pure_double (h : Double A) (y : Thin A) (s : Cliques A) :
    2^d+Greylag.live A ≤ A.length := by
  have q : Mixed A [] := by
    intro x
    rw [h x];rfl
  exact thin_bound q y s

end Ternary.Brushturkey
