import Ternary.HoopoeLedger

/-! Two units suffice to protect one extra axis. -/
namespace Ternary.Hoopoe
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}

variable {i : Fin (d+1)}

theorem soft (ih : Level d) (p : FlareCut.Balanced L) (n : Narrow L)
    (h : SomeStar L U i) (a : ∀ j : Fin d, ¬Joint L i (old i j)) :
    Enough (singles L i) (singles U i) 1 :=
  ih.basic _ _ (LimeFree.evenSingles p i) (narrow_child (child_free L i) n)
    1 (by decide) (single p h a)

theorem protect (ih : Level d) (p : FlareCut.Balanced L) (n : Narrow L)
    (h : SomeStar L U i) (t : Thin L i) :
    Enough (singles L i) (singles U i) 2 := by
  by_cases b : ∃ j : Fin d, Joint L i (old i j)
  · obtain ⟨j,hj⟩ := b
    have c := child_free L i
    have m := thin_child c (n _ (joint_solo hj))
    exact ih.saved _ _ (LimeFree.evenSingles p i) (narrow_child c n)
      j m (double_spare p h t hj)
  have a := soft ih p n h (fun j e => b ⟨j,e⟩)
  unfold Enough at *
  omega

theorem settle_spare (ih : Level d) (p : FlareCut.Balanced L)
    (n : Narrow L) (t : Thin L i) (h : Spare L U i) : Enough L U 2 := by
  have v (j) := ih.basic _ _ (LimeProfile.fixed p i j)
    (narrow_child (child_fixed L i j) n) 1 (by decide) (fixed_spare h j)
  apply settle i v (protect ih p n (some_spare h) t)
  have := reach_base L i
  omega

theorem chosen (L : List (Box (d+1))) :
    ∃ i, Solo L i ∨ ∀ k, ¬Solo L k := by
  by_cases e : ∃ i, Solo L i
  · obtain ⟨i,b⟩ := e;exact ⟨i,.inl b⟩
  exact ⟨0,.inr (fun k b => e ⟨k,b⟩)⟩

end Ternary.Hoopoe
