import Ternary.GodwitLink

/-! The only dangerous two-sheet split would require simultaneous six-cell projections. -/
namespace Ternary.Godwit
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

variable {R : Box d → Nat}

theorem Fan.light (H : Fan L F R l i j k) (q : total L R≤4)
    (e : ∀ x y : Z, x≠y → 6≤total L (layer F R l x) → 6≤total L (layer F R l y) → False) :
    5*due L F R l i j k ≤ 6*total L R := by
  have a := H.thin_bill e
  have b := H.flip.thin_bill e
  have c := H.roll.thin_bill e
  have s := layer_mass L H.f H.r
  rw [H.old.size] at s
  have h := small_three s (H.even 0).capacity (H.even 1).capacity (H.even 2).capacity
    (pulse_le ..) (pulse_le ..) (pulse_le ..) q
  simp only [due,sum3,pulse] at h a b c ⊢
  omega

theorem Fan.paired (H : Fan L F R l i j k) (q : total L R≤4)
    {x y z : Z} (a : y≠x) (b : z≠x) (c : y≠z)
    (u : 6≤total L (layer F R l x)) (v : 6≤total L (layer F R l y))
    (f : bill (score L F R l i j)=2) :
    total L R=4 ∧ total L (layer F R l x)+total L (layer F R l y)=13 ∧
    total L (layer F R l z)=0 ∧ area L (layer F R l x) i j=6 ∧ area L (layer F R l y) i j=6 := by
  have s := layer_mass L H.f H.r
  rw [H.old.size,perm3 _ a b c] at s
  unfold score at f
  rw [perm3 _ a b c] at f
  exact section_count s q u v (H.even z).not_one
    (by have := (H.even x).scores; omega) (by have := (H.even y).scores; omega) (H.even z).zero f

theorem Fan.separate (H : Fan L F R l i j k) (q : total L R≤4)
    {x y z : Z} (a : y≠x) (b : z≠x) (c : y≠z)
    (u : total L (layer F R l x)=6) (v : 6≤total L (layer F R l y))
    (f : bill (score L F R l i j)=2) (g : bill (score L F R l i k)=2)
    (r : bill (score L F R l j k)=2) : False := by
  have t := Nat.le_of_eq u.symm
  obtain ⟨_,_,n,h1,p1⟩ := H.paired q a b c t v f
  obtain ⟨_,_,_,h2,p2⟩ := H.flip.paired q a b c t v g
  obtain ⟨_,_,_,h3,p3⟩ := H.roll.paired q a b c t v r
  have e := panel_link L H.f H.r a b c n
  have D : Blend L F (layer F R l x) (layer F R l y) i j k :=
    ⟨H.old,⟨H.even x,h1,h2,h3⟩,⟨H.even y,p1,p2,p3⟩,u,e i j,e i k,e j k⟩
  have := D.intersection
  have := layer_share L F R l x
  omega

end Ternary.Godwit
