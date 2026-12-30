import Ternary.LancebillProfile

/-! Removing one whole profile costs exactly one available place. -/
namespace Ternary.Lancebill
open Lower Chart
set_option maxHeartbeats 6090000
set_option maxRecDepth 6096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d k : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Ravenhawk
open Fairyfly
open Bandbird
open Hihi
open Monarchfly
open Goldenthroat
open Pinkwing
open Silveryeye
open Russetwing
open Bluebird
open Silvercap
open Blackspur
variable {p q : Nat} {r : Frame d k} {Z : List (Sheet d)}
open Hookbill
open Kingquail
open Pygmyowl
variable {T : List (Sheet d)} {P : Window d → Prop}
open Sharpwing
open Bronzewing
open Rockpigeon
open Paintedwing
variable {n : Nat}
open Rufftail

theorem zero_few : Few 0 Z r w ↔ ¬∃ f∈Z, Reaches r w f := by
  constructor
  · rintro ⟨L,t,z⟩ ⟨f,m,y⟩
    have b := z f m y
    have u : L=[] := List.length_eq_zero_iff.mp (by omega)
    rw [u] at b
    exact List.not_mem_nil b
  intro h
  exact ⟨[],Nat.le_refl _,fun f m y => False.elim (h ⟨f,m,y⟩)⟩

theorem class_step (a : Shape r e) :
    Few (n+1) Z r w ↔ ∀ f∈Z, Reaches r w f → Few n (omitClass e f Z) r w := by
  constructor
  · rintro ⟨L,t,z⟩ f m y
    have i : profile r f∈L := z f m y
    obtain ⟨A,B,rfl⟩ := List.mem_iff_append.mp i
    simp only [List.length_append,List.length_cons] at t
    refine ⟨A++B,by rw [List.length_append];omega,?_⟩
    intro g b u
    obtain ⟨v,h⟩ := (omit_iff a).mp b
    have j : profile r g∈A++profile r f::B := z g v u
    simp only [List.mem_append,List.mem_cons] at j
    exact List.mem_append.mpr (j.imp_right (fun l => l.resolve_left (Ne.symm h)))
  intro h
  by_cases b : ∃ f∈Z, Reaches r w f
  · obtain ⟨f,m,y⟩ := b
    obtain ⟨L,t,z⟩ := h f m y
    refine ⟨profile r f::L,by rw [List.length_cons];omega,?_⟩
    intro g i u
    by_cases j : profile r f=profile r g
    · exact List.mem_cons.mpr (.inl j.symm)
    exact List.mem_cons.mpr (.inr (z g ((omit_iff a).mpr ⟨i,j⟩) u))
  exact ⟨[],Nat.zero_le _,fun f m y => False.elim (b ⟨f,m,y⟩)⟩

end Ternary.Lancebill
