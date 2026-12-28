import Ternary.BarkingowlOrder

/-! A full lowest rank is closed with a ranked complement. -/
namespace Ternary.Barkingowl
open Lower Chart
set_option maxHeartbeats 2910000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Littleauk
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
open Fishowl
variable {t : Fin d → Nat} {f : Fin 4 → Fin d}

theorem assigned (h : Order A (Solo A) t) (inj : ∀ i j, f i=f j → i=j)
    (w : ∀ i, Bottom (Solo A) t (f i)) (k : Fin d) (m : Bottom (Solo A) t k) :
    ∃ i, f i=k := by
  have q : Quad (f 0) (f 1) (f 2) (f 3) :=
    ⟨fun z => absurd (inj _ _ z) (by decide),fun z => absurd (inj _ _ z) (by decide),
      fun z => absurd (inj _ _ z) (by decide),fun z => absurd (inj _ _ z) (by decide),
      fun z => absurd (inj _ _ z) (by decide),fun z => absurd (inj _ _ z) (by decide)⟩
  rcases h.size q (w _) (w _) (w _) (w _) k m with z|z|z|z
  · exact ⟨0,z.symm⟩
  · exact ⟨1,z.symm⟩
  · exact ⟨2,z.symm⟩
  exact ⟨3,z.symm⟩

theorem closed_four (p : FlareCut.Balanced A) (m : Fills A M)
    (h : Order A (Solo A) t) (inj : ∀ i j, f i=f j → i=j)
    (w : ∀ i, Bottom (Solo A) t (f i)) : Region f A M := by
  have y := assigned h inj w
  refine ⟨inj,?_,⟨t,?_,?_⟩,p,m⟩
  · intro i k z
    have x := joint_solo z
    have a := h.down _ _ (w i).1 x z
    have b := (w i).2
    exact y k ⟨x,by omega⟩
  · intro i j a b v;exact h.down i j a.1 b.1 v
  intro i j k l a b c e s u v ij ik jk
  apply Classical.byContradiction;intro r
  have q : Quad i j k l :=
    ⟨ij,ik,fun z => r (.inl z.symm),jk,fun z => r (.inr (.inl z.symm)),
      fun z => r (.inr (.inr z.symm))⟩
  obtain ⟨z,hz⟩ := y i ⟨a.1,h.top _ _ _ _ a.1 b.1 c.1 e.1 s u v q⟩
  exact a.2 z hz

end Ternary.Barkingowl
