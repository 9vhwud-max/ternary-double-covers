import Ternary.IcterineBuy

/-! Pass the projected test with a point allowance. -/
namespace Ternary.Icterine
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem cost_count (v : Knot L) : 9≤L.length := by
  obtain ⟨a,_,_,_,ha,_⟩ := group_size v.many
  obtain ⟨u,_,h⟩ := Quartz.minimum L a
  have g := v.costs a ha u
  rw [pop_hue] at g
  have e := NovaCover.lengths L a
  have t (w) : 2*(hue L a u).length ≤ (restrictList L a w).length := (h w).1
  have := t 0
  have := t 1
  have := t 2
  simp only [sum3] at e
  omega

theorem small_free (t : A.length≤8) : ¬Obstruction A (Solo A) := by
  rintro ⟨n,V,f,r,p,k,_⟩
  have := cost_count k
  have hv : V.length≤A.length := by
    simpa only [total_const,Nat.one_mul,Nat.mul_one] using p.prices (fun _ => 1)
  omega

theorem free_payment (p : FlareCut.Balanced L) (h : Fills L U)
    {T : List (Fin (d+1))} (t : ExitSet L i T) (s : ∀ y∈T, singlesAt L y≤5)
    (e : singlesAt L i≤8) :
    Enough (singles L i) (singles U i) (1+T.length) := by
  obtain ⟨B,hb,q⟩ := star_check p h t s
  have r : (singles L i).length≤8 := by rw [LimeProfile.singles];exact e
  have := (levels d).basic _ _ (LimeFree.evenSingles p i) (small_free r) 1 (by decide) q
  unfold Enough at *
  rw [List.length_append] at this
  omega

end Ternary.Icterine
