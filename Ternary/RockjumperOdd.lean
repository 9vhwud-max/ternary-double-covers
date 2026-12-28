import Ternary.RockjumperRow

/-! All three colours have odd witness counts on this same line. -/
namespace Ternary.Rockjumper
open Lower Chart
set_option maxHeartbeats 2640000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Bulbul DawnMix
open scoped Classical
variable {d : Nat} {A M : List (Box (d+1))} {B P : List (Box (d+2))}
variable {T : Cut → Prop} {y : Cut} {w : Window d}
open Dovekie
open Shoveler
variable {r : Nat} {u : Cut} {C Q : List (Box (d+3))}
theorem spokes (z : row B y w none=0) (i : Fin 3) :
    row B y w (some i)+colour B y w i=units B y w ∧
    units B y w%2=field B y w%2 := by
  induction B with
  | nil => exact ⟨rfl,rfl⟩
  | cons b B ih =>
    rw [row_add] at z
    obtain ⟨r,t⟩ := ih (by omega)
    unfold colour at r ⊢
    rw [row_add,units_add,total_cons,field_add]
    cases e : b.2.1 with
    | one j =>
      rw [e] at z
      have s : shows none (.one j)=1 := (by decide : ∀ j, shows none (.one j)=1) j
      rw [s,Nat.one_mul] at z
      have f : mark (d:=d+1) (y,w) (Shoveler.tail b)=0 := by omega
      simp [f,t,r]
    | omitOne j =>
      rw [Goldcrest.at_letter]
      by_cases a : i=j
      · subst i
        simp [Side.hit,isPair];omega
      simp [Side.hit,isPair,a,Ne.symm a];omega

theorem all_odd (e : Even B) (h : Trigger B P y w) :
    Greylag.four (row B y w)%4=2 ∧
    ∀ i : Fin 3, colour B y w i%2=1 := by
  have o (i) := spokes (B:=B) (y:=y) (w:=w) h.1 i
  have u := (o 0).2.trans h.2.2
  rw [mass]
  refine ⟨by omega,?_⟩
  intro i
  have z : row B y w (some i)%2=0 := hits_even e _
  have k := (o i).1
  omega

end Ternary.Rockjumper
