import Ternary.OuzelSeed

/-! The three independent packs exhaust the first three ranks. -/
namespace Ternary.Ouzel
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit Rail

variable {A : List (Box 6)} {i j k l r s : Fin 6}

open Wagtail (line line_total)
open Finch (point)

theorem prior_total (A : List (Box 6)) : total A prior=C A 0+C A 1+C A 2 := by
  unfold C; rw [←total_plus,←total_plus]
  apply same; intro b _
  unfold prior; grind

theorem pack_total (A : List (Box 6)) (ij : i≠j) :
    total A (pack i j)=Xi A j+Xij A i j := by
  unfold pack; rw [total_plus,line_total,Sora.pair_total A ij]

theorem Frame.decompose (D : Frame A i j k l r s) :
    ∀ b∈A, point b+pack i j b+pack k l b+pack r s b=prior b := by
  let F := fun b => point b+pack i j b+pack k l b+pack r s b
  have f : ∀ b∈A, F b≤prior b := by
    intro b _
    have e := digits D.toLayout b
    unfold F prior point pack line pair
    grind
  have e : total A F=total A prior := by
    unfold F
    rw [total_plus,total_plus,total_plus,pack_total A D.ij,pack_total A D.kl,pack_total A D.rs,
        show total A point=C A 0 from rfl,prior_total,D.blanks j D.js,D.blanks l D.ls,D.x,D.y]
    rcases D.kind with a|a <;> omega
  exact fun _ hb => flawless f e hb

theorem Frame.early (D : Frame A i j k l r s) (B : Seed A)
    (p : ∀ v, Y A i j v≤3) (q : ∀ v, Y A k l v≤3) (z : ∀ v, Y A r s v≤3) :
    Early A := by
  have a : Clean A point := fun t _ => B.twin (fun b => footprint b t)
  have x := B.part D.cut (D.blanks i D.is') p
  have y := B.part D.left (D.blanks k D.ks) q
  have w := B.part D.right (D.blanks r D.rs) z
  exact (((a.add x).add y).add w |>.cast D.decompose).old

end Ternary.Ouzel
