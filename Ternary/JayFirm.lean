import Ternary.JayStep

/-! The unrestricted pure-list nonpoint bound and a three-exit application. -/
namespace Ternary.Jay
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem three_targets (p : FlareCut.Balanced L) (h : Fills L U)
    {T : List (Fin (d+1))} (t : ExitSet L i T) (s : ∀ y∈T, singlesAt L y≤5)
    (u : Pairs (singles L i)) (e : Solo L i) :
    Enough (singles L i) (singles U i) T.length := by
  obtain ⟨B,hb,q⟩ := star_check p h t s
  have g := firm (LimeFree.evenSingles p i) u q (single_live e)
  rw [List.length_append] at g
  unfold Enough live
  split <;> omega

/-- Three occurrences are enough for equality without testing any point. -/
def triangle : List (Box 1) :=
  [(.omitOne 0,()),(.omitOne 1,()),(.omitOne 2,())]

theorem triangle_exact : Mixed triangle [] := by
  rintro ⟨x,⟨⟩⟩
  revert x
  decide +kernel

theorem triangle_pure : Pairs triangle := by
  rintro j ⟨b,hb,v,e⟩
  have u : j=0 := by omega
  subst j
  unfold triangle at hb
  rcases List.mem_cons.mp hb with rfl|h
  · change Side.omitOne 0=.one v at e;contradiction
  rcases List.mem_cons.mp h with rfl|h
  · change Side.omitOne 1=.one v at e;contradiction
  have : b=(.omitOne 2,()) := List.mem_singleton.mp h
  subst b
  change Side.omitOne 2=.one v at e;contradiction

theorem triangle_tight : CheckAt triangle [] 1 ∧ triangle.length=2^1+1 := by
  exact ⟨fun x _ => Quartz.fills triangle_exact x,rfl⟩

end Ternary.Jay
