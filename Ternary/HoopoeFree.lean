import Ternary.HoopoeWitness

/-! Transfer an exemption to the free child. -/
namespace Ternary.Hoopoe
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}

variable {i : Fin (d+1)}

def Each (L U : List (Box (d+1))) (i : Fin (d+1)) :=
  ∀ x, Paid L U (KiteFace.star i x)

def SomeStar (L U : List (Box (d+1))) (i : Fin (d+1)) :=
  ∀ x, HasStar x → Paid L U (KiteFace.star i x)

theorem each {e : Nat} (h : CheckAt L U e) (i : Fin (d+1)) : Each L U i :=
  fun x => h _ (.inr ⟨i,at_star x i⟩)

theorem some_spare (h : Spare L U i) : SomeStar L U i := by
  rintro x ⟨j,e⟩
  exact h _ ⟨old i j,old_ne i j,(old_window x i none j).trans e⟩

theorem fresh (p : FlareCut.Balanced L) (h : Each L U i) (n : ¬Tri L i) :
    CheckAt (singles L i) (singles U i) 0 := by
  intro x _
  exact Classical.byContradiction fun e => n (loss p i x (h x) e).1

theorem single (p : FlareCut.Balanced L) (h : SomeStar L U i)
    (n : ∀ j : Fin d, ¬Joint L i (old i j)) :
    CheckAt (singles L i) (singles U i) 1 := by
  intro x t
  have r : HasStar x := t.resolve_left (by decide)
  obtain ⟨j,e⟩ := r
  exact Classical.byContradiction fun b =>
    n _ ((loss p i x (h x ⟨j,e⟩) b).2 j e)

theorem double_spare (p : FlareCut.Balanced L) (h : SomeStar L U i)
    (t : Thin L i) {j : Fin d} (a : Joint L i (old i j)) :
    Spare (singles L i) (singles U i) j := by
  rintro x ⟨k,e,w⟩
  apply Classical.byContradiction
  intro b
  have z := (loss p i x (h x ⟨k,w⟩) b).2 k w
  exact e (old_inj i k j (t _ _ z a))

end Ternary.Hoopoe
