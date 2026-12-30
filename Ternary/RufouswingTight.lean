import Ternary.RufouswingSlot

/-! Every panel admits a tight template. -/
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

theorem tight_exists (h : Panel A) : ∃ e, Fit e A ∧ Tight e A := by
  induction d with
  | zero => exact ⟨(),fun _ _ => trivial,trivial⟩
  | succ d ih =>
    obtain ⟨f,p,q⟩ := ih (panel_sub h (L:=Row A) (fun _ m => m))
    obtain ⟨a,u,v⟩ := choose_slot h
    refine ⟨(a,f),fun b m => ⟨u b m,p b.2 ?_⟩,v,q⟩
    exact List.mem_map.mpr ⟨b,m,rfl⟩

theorem slots (m : Matches e b) : singles e+pairs b=d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have a := ih m.2
    have c := m.1
    rw [singles,pairs]
    cases q : e.1 with
    | none =>
      cases r : b.1 <;> simp [q,r,isPair] at c ⊢
      omega
    | some s =>
      have t : b.1=s := by simpa [q] using c
      cases s <;> simp [t,zed] <;> omega

theorem supported {E : Sheet (d+1)} (h : Fit E B) (u : Tight E B) (n : B≠[])
    (v : Fin 3) (q : port E.1 (some v)=1) : ∃ b∈B, b.1.hit v=1 := by
  cases a : E.1 with
  | none => exact u.1 a v
  | some s =>
    obtain ⟨b,m⟩ := List.exists_mem_of_ne_nil _ n
    refine ⟨b,m,?_⟩
    rw [fit_const h a b m]
    rw [a] at q
    exact q

end Ternary.Rufouswing
