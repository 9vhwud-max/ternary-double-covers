import Ternary.JackdawSilent

/-! Split two protected directions, charging flat children only. -/
namespace Ternary.Jackdaw
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}

variable {i : Fin (d+1)} {k : Fin d}

theorem outer_fixed (h : Outside L U i (old i k)) (v : Fin 3) :
    Spare (restrictList L i v) (restrictList U i v) k := by
  rintro x ⟨j,t,e⟩
  apply pay_fixed
  exact h _ ⟨old i j,old_ne i j,fun y => t (old_inj i _ _ y),(old_window _ _ _ _).trans e⟩

theorem outer_free (p : FlareCut.Balanced L) (g : Back L i (old i k))
    (h : Outside L U i (old i k)) : Spare (singles L i) (singles U i) k := by
  rintro x ⟨j,t,e⟩
  have r : old i j ≠ old i k := fun y => t (old_inj i _ _ y)
  have z := h (KiteFace.star i x) ⟨old i j,old_ne i j,r,(old_window x i none j).trans e⟩
  exact Classical.byContradiction fun b => r (g _ ((loss p i x z b).2 j e))

theorem fixed_positive (t : Tri L i) (v : Fin 3) :
    0 < (restrictList L i v).length := by
  obtain ⟨u,h,_⟩ := cover_two v v
  obtain ⟨b,m,e⟩ := t u
  rw [←e] at h
  exact List.length_pos_of_mem (letter_mem m h)

theorem letter_price (y : ∀ j, Weak (restrictList L i j) (restrictList U i j) k)
    (t : Tri L i) {b : Box (d+1)}
    (g : ∀ v, (axis b i).hit v=1 → ¬Same (restrictList L i v) k) (v : Fin 3) :
    2^d+(axis b i).hit v ≤ (restrictList L i v).length+(restrictList U i v).length+1 := by
  have r : (axis b i).hit v=0 ∨ (axis b i).hit v=1 := by
    cases axis b i <;> simp only [Side.hit] <;> split <;> simp
  rcases r with e|e
  · have a := (y v).1
    have z := fixed_positive t v
    unfold Enough live at a
    split at a <;> omega
  have := (y v).2 (g v e)
  omega

theorem free_price (y : Weak (singles L i) (singles U i) k) {b : Box (d+1)} (m : b∈L) :
    2^d ≤ (singles L i).length+(singles U i).length+DawnMix.size (axis b i) := by
  have a := y.1
  unfold Enough live at a
  cases e : axis b i with
  | one v =>
    have := List.length_pos_of_mem (free_mem m e)
    rw [show DawnMix.size (.one v) = 1 from side_mass _]
    split at a <;> omega
  | omitOne v =>
    rw [show DawnMix.size (.omitOne v) = 2 from side_mass _]
    split at a <;> omega

end Ternary.Jackdaw
