import Ternary.HamerkopRound

/-! Restricting the source criterion to the rich coordinates. -/
namespace Ternary.Hamerkop
open Lower Chart
set_option maxHeartbeats 2740000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Kittiwake Silvereye
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {C : List (Ticket d)} {P Q : Ticket d} {S : Fin d → Prop}
  {D : List (Ticket (d+1))} {i : Fin (d+1)}

theorem on_rich (r : Pull L U i A M) (c : Child L i A)
    (g : Play L U (Rich L)) : Play A M (Rich A) :=
  play_down r (fun _ h => rich_old c h) g

def RateRich (d : Nat) :=
  ∀ A M : List (Box d), FlareCut.Balanced A → Play A M (Rich A) → Fills A M → Enough A M 0

theorem purchase (ih : RateRich d) (p : FlareCut.Balanced L) (g : Play L U (Rich L))
    (h : Fills L U) (i : Fin (d+1)) (v : Fin 3) :
    Enough (singles L i) (singles U i) (pop L i v) := by
  have r := on_rich (pull_extra L U i (KiteCore.bucket L i (.omitOne v))) (child_free L i) g
  have z := ih _ _ (LimeFree.evenSingles p i) r (Umbra.glue p h i v)
  unfold Enough at *
  rw [List.length_append,LimeFree.hueSize] at z
  rw [pop_hue];omega

theorem increase (ih : RateRich d) : RateRich (d+1) := by
  intro L U p g h
  by_cases b : ∃ i, Solo L i ∧ ∃ v, pop L i v≤3
  · obtain ⟨i,s,v,hv⟩ := b
    have y (j) : Enough (restrictList L i j) (restrictList U i j) 0 :=
      ih _ _ (LimeProfile.fixed p i j)
        (on_rich (pull_letter L U i j) (child_fixed L i j) g)
        (fun x => pay_fixed L U i j x (h _))
    by_cases t : Tri L i
    · apply settle i y (purchase ih p g h i v)
      have := reach_all t s
      have : live L ≤ 1 := by unfold live;split <;> decide
      omega
    obtain ⟨u,hu⟩ := no_hue t
    apply settle i y (purchase ih p g h i u)
    have := reach_base L i
    omega
  have e : Rich L = Solo L := by
    funext i;apply propext
    exact ⟨fun t => t.1,
      fun s => ⟨s,fun v => Nat.le_of_not_gt (fun k => b ⟨i,s,v,by omega⟩)⟩⟩
  rw [e] at g
  exact at_start p g h

theorem rich_bound (d : Nat) : RateRich d := by
  induction d with
  | zero =>
    intro A M p _ h
    exact Kittiwake.certified p h (by trivial)
  | succ d ih => exact increase ih

theorem mixed_bound (h : Mixed A M) (s : Play A M (Rich A)) :
    2^d+live A ≤ A.length+M.length :=
  rich_bound d _ _ (fun x => by have := h x;omega) s (Quartz.fills h)

theorem double_bound (h : Double A) (s : Play A [] (Rich A)) : 2^d < A.length := by
  have y : Mixed A [] := by intro x;rw [h x];rfl
  have t := mixed_bound y s
  unfold live at t
  simp only [List.length_nil] at t
  have := Nat.two_pow_pos d
  split at t <;> omega

end Ternary.Hamerkop
