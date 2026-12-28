import Ternary.PratincoleDemo

/-! This row costs one even though no single sheet carries it. -/
namespace Ternary.Pratincole
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


theorem escape (s : Option Side) : ∃ u : Cut, admits u s≠1 := by
  cases s with
  | none => exact ⟨none,by decide⟩
  | some s =>
    cases s with
    | one v => exact ⟨some (v+1),by revert v;decide⟩
    | omitOne v => exact ⟨none,by revert v;decide⟩

theorem no_sheet (e : Sheet 2) : ∃ w, Lost [demo] w ∧ ¬Inside e w := by
  obtain ⟨u,h⟩ := escape e.2.1
  exact ⟨row u,lost_row u,fun hi => h hi.2.1⟩

def charges := (price (tripleTest demo),
  price (tripleTest (demo.map (fun b => b.2))),
  price (tripleTest (demo.map (fun b => b.2.2))))

theorem sample : charges=(1,2,0) ∧ ∀ v, Hoopoe.pop demo 0 v=3 := by
  decide +kernel

theorem passes : ∀ i, rate demo i≤2 := by
  have h0 : rate demo 0=1 := by rw [rate_zero,compute]; exact congrArg Prod.fst sample.1
  have h1 : rate demo (0 : Fin 2).succ=2 := by
    rw [rate_succ,rate_zero,compute];exact congrArg (fun x => x.2.1) sample.1
  have h2 : rate demo (0 : Fin 1).succ.succ=0 := by
    rw [rate_succ,rate_succ,rate_zero,compute,List.map_map]
    exact congrArg (fun x => x.2.2) sample.1
  have he : ∀ i : Fin 3, i=0 ∨ i=(0 : Fin 2).succ ∨ i=(0 : Fin 1).succ.succ := by decide
  intro i
  rcases he i with rfl|rfl|rfl <;> omega

theorem example_bound : 2^3+Greylag.live demo≤demo.length+masks.length :=
  single_group physical passes

end Ternary.Pratincole
