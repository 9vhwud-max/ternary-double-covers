import Ternary.RufouswingTight

/-! Choosing one occurrence to hit a prescribed singleton. -/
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

/-- Hit every letter demanded by a fixed singleton of the other template. -/
def Answers : {d : Nat} → Sheet d → Box d → Prop
  | 0, _, _ => True
  | _+1, e, b => (∀ v, e.1=some (.one v) → b.1.hit v=1) ∧ Answers e.2 b.2

theorem empty_demand (z : singles e=0) (b : Box d) : Answers e b := by
  induction d with
  | zero => trivial
  | succ d ih =>
    rw [singles] at z
    refine ⟨?_,ih (by omega) _⟩
    intro v h
    simp [h,zed] at z

theorem singleton_port (u : Cut) (v : Fin 3) (h : port (some (.one v)) u=1) :
    u=some v := by
  cases u with
  | none => contradiction
  | some a =>
    have : a=v := by simpa [port,Side.hit] using h
    rw [this]

theorem select_box (h : Fit e A) (t : Tight e A) (n : A≠[]) (a : strip e w=1)
    (q : strip f w=1) (l : singles f≤1) :
    ∃ b∈A, Answers f b := by
  induction d with
  | zero =>
    obtain ⟨b,m⟩ := List.exists_mem_of_ne_nil _ n
    exact ⟨b,m,trivial⟩
  | succ d ih =>
    rw [singles] at l
    obtain ⟨p,r⟩ := split_strip a
    obtain ⟨u,s⟩ := split_strip q
    by_cases j : ∃ v, f.1=some (.one v)
    · obtain ⟨v,j⟩ := j
      rw [j] at u l
      rw [singleton_port w.1 v u] at p
      obtain ⟨b,m,i⟩ := supported h t n v p
      refine ⟨b,m,?_,empty_demand (by simp [zed] at l;omega) b.2⟩
      intro y g
      have : v=y := by simpa [j] using g
      rw [←this];exact i
    have rn : Row A≠[] := by simpa [Row] using n
    obtain ⟨c,m,u⟩ := ih (fit_row h) t.2 rn r s (by omega)
    obtain ⟨b,k,rfl⟩ := List.mem_map.mp m
    exact ⟨b,k,fun v y => False.elim (j ⟨v,y⟩),u⟩

end Ternary.Potoobird
