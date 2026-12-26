import Ternary.JackdawJoint

/-! Charge the free child using a pair of reverse witnesses. -/
namespace Ternary.Jackdaw
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}

variable {i : Fin (d+1)}

theorem thin_free (ih : Stage d) (p : FlareCut.Balanced L) (s : Series L)
    {R : Fin (d+1) → Prop} (r : Basin L R) (ri : R i)
    (t : Thin L i) (h : Each L U i) :
    Enough (singles L i) (singles U i) 2 := by
  have c := child_free L i
  have b := LimeFree.evenSingles p i
  have a := descend_series c s
  have g : SomeStar L U i := fun x _ => h x
  by_cases z : ∃ j, Joint L i (old i j)
  · obtain ⟨j,q⟩ := z
    exact ih.short _ _ b a j (brief_child r c ri (r.closed _ _ ri q))
      (double_spare p g t q)
  have v := ih.plain _ _ b a 1 (by decide) (Hoopoe.single p g (fun j q => z ⟨j,q⟩))
  unfold Enough at *
  omega

theorem choose_cut (ih : Stage d) (p : FlareCut.Balanced L) (s : Series L)
    (z : ∃ i, Solo L i) {e : Nat} (h : CheckAt L U e) :
    ∃ i, Solo L i ∧ Enough (singles L i) (singles U i) 2 := by
  obtain ⟨R,r⟩ := basin s z
  by_cases b : ∃ i, R i ∧ Thin L i
  · obtain ⟨i,t,v⟩ := b
    exact ⟨i,r.mixed _ t,thin_free ih p s r t v (each h i)⟩
  obtain ⟨i,t⟩ := r.used
  exact ⟨i,r.mixed _ t,strong_free ih p s r
    (fun j u q => b ⟨j,u,q⟩) t (each h i)⟩

end Ternary.Jackdaw
