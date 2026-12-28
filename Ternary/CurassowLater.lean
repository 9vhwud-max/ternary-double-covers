import Ternary.CurassowThree

/-! A discarded half-unit also forces an open coordinate strictly later. -/
namespace Ternary.Curassow
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird

theorem later_open (h : Panel L) (q : pulse (firstBit L)=1) :
    ∃ j : Fin d, OpenAxis (firstBit L) j.succ := by
  apply Classical.byContradiction;intro no
  have x (i : Fin d) :
      ∃ s : Side, ∀ a w, cut (firstBit L) a w=1 → shows (axis w i) s=1 := by
    obtain ⟨s,g⟩ := closed_axis (show ¬OpenAxis (firstBit L) i.succ from
      fun k => no ⟨i,k⟩)
    exact ⟨s,fun a w p => g (a,w) p⟩
  obtain ⟨b,z⟩ := make_mask (cut (firstBit L)) x
  have e : save (firstBit L)=1 := by have := three h q;rw [save,this]
  obtain ⟨⟨u,w⟩,k⟩ := (detected h).mp e
  have m : mark w b=1 := z u w k
  have a (v : Cut) : save (cut (firstBit L) v)=cut (firstBit L) v w := by
    have p := child_small h v
    by_cases t : save (cut (firstBit L) v)=0
    · have := child_digit L v w;omega
    have r (y : Window d) : cut (firstBit L) v y≤mark y b := by
      have r : cut (firstBit L) v y≤1 := digit _ _
      by_cases y₀ : cut (firstBit L) v y=1
      · exact Nat.le_of_eq (y₀.trans (z v y y₀).symm)
      omega
    have g := tight b r (by omega)
    have y : cut (firstBit L) v w=1 := by rw [g];exact m
    omega
  have s := three h q
  have y := sum_even L w
  simp only [Greylag.four,a] at s
  simp only [Greylag.four] at y
  omega

end Ternary.Curassow
