import Ternary.RockjumperMark

/-! Lift visible pure witnesses through a deferred column. -/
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
theorem distinct_tip {α : Type} {x y : Word α d} {i j : α}
    (e : sn x i=sn y j) : x=y ∧ i=j := by
  induction d with
  | zero => exact ⟨rfl,congrArg Prod.fst e⟩
  | succ d ih =>
    obtain ⟨a,b⟩ := ih (congrArg Prod.snd e)
    have g := congrArg Prod.fst e
    exact ⟨Prod.ext g a,b⟩

theorem tip_pair (t : Tip u Pair B A) (b : Box (d+2)) (hb : b∈B) :
    ∃ (c : Box (d+1)) (i : Fin 3), b=sn c (.omitOne i) := by
  induction t with
  | nil => contradiction
  | cons c a g t ih =>
    rcases List.mem_cons.mp hb with rfl|r
    · obtain ⟨i,rfl⟩ := g
      exact ⟨c,i,rfl⟩
    exact ih r

theorem tip_mem {p : Side → Prop} (t : Tip u p B A) {c : Box (d+1)} {a : Side}
    (hb : sn c a∈B) (j : shows u a=1) : c∈A := by
  induction t with
  | nil => contradiction
  | cons b s g t ih =>
    rcases List.mem_cons.mp hb with h|h
    · obtain ⟨rfl,rfl⟩ := distinct_tip h
      rw [ite_eq_left j]
      exact List.mem_cons_self
    split
    · exact List.mem_cons_of_mem b (ih h)
    exact ih h

theorem tip_wide (f : ∀ u, ∃ A, Tip u Pair B A ∧ Wide A) : Wide B := by
  intro b hb
  obtain ⟨L,t,_⟩ := f none
  obtain ⟨c,i,rfl⟩ := tip_pair t b hb
  obtain ⟨u,s⟩ := (by decide : ∀ i, ∃ j, shows (some j) (.omitOne i)=1) i
  obtain ⟨R,g,k⟩ := f (some u)
  exact sn_pair (k c (tip_mem g hb s)) i

theorem tip_lit (h : Tip u Pair B A) (l : lit A y) : lit B y := by
  induction h with
  | nil => simp [lit] at l
  | @cons X Y b c g h ih =>
    obtain ⟨i,rfl⟩ := g
    by_cases z : lit Y y
    · obtain ⟨p,hp,f,r⟩ := ih z
      exact ⟨p,List.mem_cons_of_mem _ hp,f,r⟩
    split at l
    · obtain ⟨a,ha,q,t⟩ := l
      rcases List.mem_cons.mp ha with rfl|r
      · exact ⟨_,List.mem_cons_self,sn_pair q i,t⟩
      exact (z ⟨a,r,q,t⟩).elim
    exact (z l).elim

end Ternary.Rockjumper
