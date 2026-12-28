import Ternary.FishowlExit

/-! One rank of size four below arbitrarily many ranks of size at most three. -/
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
def Bottom {I : Type} (P : I → Prop) (t : I → Nat) (i : I) := P i ∧ t i=0

/-- The rank zero class is allowed four members instead of three. -/
structure Order (A : List (Box d)) (P : Fin d → Prop) (t : Fin d → Nat) : Prop where
  down : ∀ i j, P i → P j → Joint A i j → t j≤t i
  top : ∀ i j k l, P i → P j → P k → P l →
    t j=t i → t k=t i → t l=t i → Quad i j k l → t i=0
  size : Small (Bottom P t)

def Scheme (A : List (Box d)) (P : Fin d → Prop) := ∃ t, Order A P t

variable {t : Fin d → Nat} {P : Fin d → Prop}

theorem project {i : Fin (d+1)} (r : Child L i A)
    {F : Fin (d+1) → Prop} {g : Fin (d+1) → Nat} (h : Order L F g)
    (b : ∀ j, P j → F (old i j)) : Order A P (fun j => g (old i j)) := by
  refine ⟨fun j k a v z => h.down _ _ (b j a) (b k v) (joint_old r z),?_,?_⟩
  · intro j k l u a v e f m n p q
    apply h.top _ _ _ _ (b j a) (b k v) (b l e) (b u f) m n p
    exact ⟨fun x => q.ab (old_inj i _ _ x),fun x => q.ac (old_inj i _ _ x),
      fun x => q.ad (old_inj i _ _ x),fun x => q.bc (old_inj i _ _ x),
      fun x => q.bd (old_inj i _ _ x),fun x => q.cd (old_inj i _ _ x)⟩
  exact Scops.inherits h.size (old_inj i) (fun j z => ⟨b j z.1,z.2⟩)

theorem plan (h : Order A P t) (n : ∀ i j k l, Quad i j k l →
    Bottom P t i → Bottom P t j → Bottom P t k → Bottom P t l → False) :
    Plan A P t := by
  refine ⟨h.down,?_⟩
  intro i j k l a b c e x y z ij ik jk
  apply Classical.byContradiction;intro r
  have q : Quad i j k l :=
    ⟨ij,ik,fun v => r (.inl v.symm),jk,fun v => r (.inr (.inl v.symm)),
      fun v => r (.inr (.inr v.symm))⟩
  have f := h.top _ _ _ _ a b c e x y z q
  exact n _ _ _ _ q ⟨a,f⟩ ⟨b,x.trans f⟩ ⟨c,y.trans f⟩ ⟨e,z.trans f⟩

theorem after {i : Fin (d+1)} {g : Fin (d+1) → Nat}
    (h : Order L (Solo L) g) (m : Bottom (Solo L) g i) (r : Child L i A) :
    Series A := by
  have w := project r h (P:=Solo A) (fun _ z => solo_old r z)
  refine ⟨_,plan w ?_⟩
  intro a b c e q ha hb hc he
  have y (j) (z : Bottom (Solo A) (fun v => g (old i v)) j) :
      Bottom (Solo L) g (old i j) := ⟨solo_old r z.1,z.2⟩
  have g' : Quad (old i a) (old i b) (old i c) (old i e) :=
    ⟨fun x => q.ab (old_inj i _ _ x),fun x => q.ac (old_inj i _ _ x),
      fun x => q.ad (old_inj i _ _ x),fun x => q.bc (old_inj i _ _ x),
      fun x => q.bd (old_inj i _ _ x),fun x => q.cd (old_inj i _ _ x)⟩
  rcases h.size g' (y _ ha) (y _ hb) (y _ hc) (y _ he) i m with z|z|z|z <;>
    exact old_ne _ _ z.symm

end Ternary.Barkingowl
