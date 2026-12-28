import Ternary.LittleaukSize

/-! One possible target still gives a shifted star price of at least six. -/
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
theorem sole_spare (q : Model g L U) (b : ∀ t, Joint L (g i) t → t=g j)
    {a : Fin d} (r : old (g i) a=g j) :
    Spare (singles L (g i)) (singles U (g i)) a := by
  rintro x ⟨k,t,z⟩
  apply Classical.byContradiction;intro m
  have y := (loss q.even (g i) x (q.fills _) m).2 k z
  exact t (old_inj _ _ _ ((b _ y).trans r.symm))

theorem spared_star {a : Fin (d+1)} (p : FlareCut.Balanced L) (h : Spare L U a)
    (v : ¬Tri L a) : CheckAt (singles L a) (singles U a) 1 := by
  intro x w
  have u : HasStar x := w.resolve_left (by decide)
  apply Classical.byContradiction;intro b
  exact v (loss p a x (some_spare h x u) b).1

theorem thin_expense {g : Fin 4 → Fin (d+1+1)} {L U : List (Box (d+1+1))}
    (q : Model g L U) (s : Series (singles L (g i))) (e : i≠j)
    {a : Fin (d+1)} (r : old (g i) a=g j)
    (m : Spare (singles L (g i)) (singles U (g i)) a) :
    6≤toll g L U [(i,none)] := by
  let C := singles L (g i)
  let D := singles U (g i)
  have y : FlareCut.Balanced C := LimeFree.evenSingles q.even _
  have z (u : Fin 3) : 2^d+live (restrictList C a u) ≤
      (restrictList C a u).length+(restrictList D a u).length+1 :=
    (stages d).plain _ _ (LimeProfile.fixed y a u)
      (descend_series (child_fixed _ _ _) s) 1 (by decide) (fixed_spare m u)
  have b (u : Cut) : 2^d+toll g L U [(j,u),(i,none)] =
      (takeCut C a u).length + (takeCut D a u).length + 4 := toll_two q i j none u e r
  have t := balance q (valid_one i none) (free_one e.symm none)
  have w (u : Fin 3) :
      3+live (restrictList C a u) ≤ toll g L U [(j,some u),(i,none)] := by
    have hm := b (some u)
    simp only [takeCut] at hm
    have := z u;omega
  have := w 0;have := w 1;have := w 2
  simp only [Greylag.four] at t
  by_cases h : Tri C a
  · have v := reach_tri h
    simp only [reach,sum3] at v
    omega
  have v : Enough (singles C a) (singles D a) 1 :=
    (stages d).plain _ _ (LimeFree.evenSingles y a)
      (descend_series (child_free _ _) s) 1 (by decide) (spared_star y m h)
  have hm := b none
  simp only [takeCut] at hm
  unfold Enough at v
  omega

end Ternary.Littleauk
