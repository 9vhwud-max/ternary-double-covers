import Ternary.LittleaukTarget

/-! A strict weighted bound with up to four mixed positions in arbitrary dimension. -/
namespace Ternary.Littleauk
open Lower Chart
set_option maxHeartbeats 2810000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola Songlark
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {g : Fin 4 → Fin (d+1)} {i j k l : Fin 4}
def pick {I : Type} (a b c d : I) (i : Fin 4) :=
  if i=0 then a else if i=1 then b else if i=2 then c else d

theorem pick_inj {I : Type} {a b c d : I} (q : Quad a b c d)
    (i j : Fin 4) (e : pick a b c d i=pick a b c d j) : i=j := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := q
  have y (k : Fin 4) : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases y i with rfl|rfl|rfl|rfl <;> rcases y j with rfl|rfl|rfl|rfl <;>
    simp [pick] at e ⊢ <;> grind only

theorem four_mixed (p : FlareCut.Balanced L) (h : Fills L U) (w : Small (Solo L))
    {a b c r : Fin (d+1)} (y : Quad a b c r)
    (wa : Solo L a) (wb : Solo L b) (wc : Solo L c) (wr : Solo L r) :
    Enough L U 0 := by
  let g := pick a b c r
  have s (j : Fin 4) : Solo L (g j) := by
    unfold g pick;split
    · exact wa
    split
    · exact wb
    split
    · exact wc
    exact wr
  have q : Model g L U := by
    refine ⟨pick_inj y,?_,p,h⟩
    intro k m
    rcases w y wa wb wc wr _ m with rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    exact ⟨3,rfl⟩
  obtain ⟨i,t⟩ := some_star q w s
  exact settle_star p h w (s i) t

theorem at_most_four (p : FlareCut.Balanced A) (h : Fills A M) (w : Small (Solo A)) :
    2^d+live A≤A.length+M.length := by
  by_cases z : Jackdaw.Three A
  · exact three_rich p h z
  apply Classical.byContradiction;intro b
  apply z
  intro i j k l a c e f x y t
  apply Classical.byContradiction;intro r
  have q : Quad i j k l :=
    ⟨x,y,fun v => r (.inl v.symm),t,fun v => r (.inr (.inl v.symm)),
      fun v => r (.inr (.inr v.symm))⟩
  cases d with
  | zero => exact Fin.elim0 i
  | succ d => exact b (four_mixed p h w q a.1 c.1 e.1 f.1)

end Ternary.Littleauk
