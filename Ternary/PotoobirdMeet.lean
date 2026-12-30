import Ternary.PotoobirdDemand

/-! Automatic separation by two actual witnesses. -/
namespace Ternary.Potoobird
open Lower Chart
set_option maxHeartbeats 5400000
set_option maxRecDepth 5406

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

theorem pin {E : Sheet (d+1)} {b : Box (d+1)} {v : Fin 3}
    (m : Matches E b) (k : b.1=.one v) : E.1=some (.one v) := by
  have a := m.1
  cases q : E.1 with
  | none => simp [q,k,isPair] at a
  | some s =>
    have i : b.1=s := by simpa [q] using a
    rw [←i,k]

theorem compatible_meet (h : Matches e b) (g : Matches f c)
    (u : Answers f b) (v : Answers e c) : Meet b c := by
  induction d with
  | zero => exact ⟨(),rfl,rfl⟩
  | succ d ih =>
    obtain ⟨z,t,k⟩ := ih h.2 g.2 u.2 v.2
    have x : ∃ a, b.1.hit a=1 ∧ c.1.hit a=1 := by
      cases m : b.1 with
      | one a => exact ⟨a,by simp [Side.hit],v.1 a (pin h m)⟩
      | omitOne a =>
        cases n : c.1 with
        | one y =>
          have i := u.1 y (pin g n)
          rw [m] at i
          exact ⟨y,i,by simp [Side.hit]⟩
        | omitOne y =>
          exact (by decide : ∀ a y, ∃ x, (Side.omitOne a).hit x=1 ∧
            (Side.omitOne y).hit x=1) a y
    obtain ⟨a,i,j⟩ := x
    exact ⟨(a,z),by simp [hit,i,t],by simp [hit,j,k]⟩

theorem automatic (h : Fit e A) (t : Tight e A) (n : A≠[]) (a : singles e≤1)
    (g : Fit f D) (s : Tight f D) (m : D≠[]) (r : singles f≤1)
    (p : Apart A D) : Separated e f := by
  intro w i
  refine (strip01 _ _).resolve_right (fun j => ?_)
  obtain ⟨b,k,u⟩ := select_box h t n i j r
  obtain ⟨c,l,v⟩ := select_box g s m j i a
  exact p b k c l (compatible_meet (h b k) (g c l) u v)

end Ternary.Potoobird
