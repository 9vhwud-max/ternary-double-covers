import Ternary.DrongoStar

/-! Products preserve the panel property on the concatenated coordinate list. -/
namespace Ternary.Drongo
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow

variable {k : Nat} {B : List (Box k)}

theorem block_axis (i : Fin (k+d)) :
    (∃ a : Fin d, ∀ b : Box d, ∀ c : Box k, axis (stack b c) i=axis b a) ∨
    (∃ a : Fin k, ∀ b : Box d, ∀ c : Box k, axis (stack b c) i=axis c a) := by
  induction d with
  | zero => exact .inr ⟨i,fun _ _ => rfl⟩
  | succ d ih =>
    cases i using Fin.cases with
    | zero => exact .inl ⟨0,fun _ _ => rfl⟩
    | succ j =>
      rcases ih j with ⟨a,q⟩|⟨a,q⟩
      · exact .inl ⟨a.succ,fun b c => q b.2 c⟩
      exact .inr ⟨a,fun b c => q b.2 c⟩

theorem inherit_slot {l : Nat} {D : List (Box l)} (p : Panel A)
    (i : Fin l) (a : Fin d) (u : ∀ y∈D, ∃ b∈A, axis y i=axis b a) :
    (∀ c∈D, zed (axis c i)=0) ∨ ∃ v, ∀ c∈D, axis c i=.one v := by
  rcases p a with q|⟨v,q⟩
  · left;intro c m;obtain ⟨b,h,t⟩ := u c m;rw [t,q b h]
  refine .inr ⟨v,fun c m => ?_⟩
  obtain ⟨b,h,t⟩ := u c m;exact t.trans (q b h)

theorem panel_product (p : Panel A) (q : Panel B) : Panel (product A B) := by
  intro i
  rcases block_axis (k:=k) (d:=d) i with ⟨a,g⟩|⟨a,g⟩
  · apply inherit_slot p i a
    intro y m
    obtain ⟨b,t,v⟩ := List.mem_flatMap.mp m
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp v
    exact ⟨b,t,g b c⟩
  apply inherit_slot q i a
  intro y m
  obtain ⟨b,_,v⟩ := List.mem_flatMap.mp m
  obtain ⟨c,t,rfl⟩ := List.mem_map.mp v
  exact ⟨c,t,g b c⟩

end Ternary.Drongo
