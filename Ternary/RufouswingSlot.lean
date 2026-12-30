import Ternary.SparrowlarkConservation

/-! Free slots in a tight template see all three letters. -/
namespace Ternary.Rufouswing
open Lower Chart
set_option maxHeartbeats 5390000
set_option maxRecDepth 5396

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

/-- A tight template leaves no common restriction hidden in a free slot. -/
def Tight : {d : Nat} → Sheet d → List (Box d) → Prop
  | 0, _, _ => True
  | _+1, e, B =>
    (e.1=none → ∀ v : Fin 3, ∃ b∈B, b.1.hit v=1) ∧ Tight e.2 (Row B)

theorem full_letters (h : DoubleSide B) (q : ¬∃ s, Constant B s) (v : Fin 3) :
    ∃ b∈B, b.1.hit v=1 := by
  apply Classical.byContradiction;intro a
  apply q
  refine ⟨.omitOne v,fun b m => ?_⟩
  have s := h b m
  have t : b.1.hit v≠1 := fun e => a ⟨b,m,e⟩
  cases p : b.1 with
  | one u => simp [p,zed] at s
  | omitOne u =>
    have : v=u := by simpa [p,Side.hit] using t
    rw [this]

theorem choose_slot (h : Panel B) :
    ∃ a : Option Side,
    (∀ b∈B, match a with | none => isPair b.1=1 | some s => b.1=s) ∧
    (a=none → ∀ v : Fin 3, ∃ b∈B, b.1.hit v=1) := by
  by_cases q : ∃ s, Constant B s
  · obtain ⟨s,p⟩ := q
    exact ⟨some s,p,by intro g;contradiction⟩
  rcases fork h with b|⟨u,b⟩
  · refine ⟨none,?_,fun _ => full_letters b q⟩
    intro c m
    have t := b c m
    change isPair c.1=1
    cases a : c.1 <;> simp [a,zed,isPair] at t ⊢
  exact False.elim (q ⟨.one u,b⟩)

end Ternary.Rufouswing
