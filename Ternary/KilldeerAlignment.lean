import Ternary.KilldeerEighteen

/-! The simultaneous triple is impossible: a forced alignment away from both marks. -/
namespace Ternary.Killdeer
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem different (h : Double L) (f : Slot L true t j s v) (g : Slot L true j s t w)
    (n : u≠r) (k : weak L s t j u v w=1) (q : weak L s t j r l z=1) :
    v≠l ∧ w≠z := by
  constructor
  · intro a
    subst l
    rw [weak_rot L s t j] at k q
    exact n (unique_hole h f k q).2
  intro b
  subst z
  rw [weak_rot L s t j,weak_rot L t j s] at k q
  exact n (unique_hole h g k q).1

theorem no_triple (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (g : Slot L true j s t w)
    (n : u≠α) (y : r≠α) (p : u≠r) (e : Six s t j a b c) :
    weak L s t j u v w≠1 := by
  intro k
  obtain ⟨l,z,q⟩ := at_hole h (d r y)
  obtain ⟨i,o⟩ := different h f g p k q
  have := need_eighteen h (d u n) (d r y) f g k q i o
  have := not_full h m d f n k e
  omega

/-- In pattern 2,1,1, both holes on the doubled axis coincide in
their transverse coordinates, away from both marked letters. -/
theorem alignment (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (g : Slot L true j s t w)
    (n : u≠α) (y : r≠α) (p : u≠r) (e : Six s t j a b c) :
    ∃ l z, v≠l ∧ w≠z ∧ weak L s t j u l z=1 ∧ weak L s t j r l z=1 := by
  rcases two_choices h m d f g n y p e with ⟨l,z,k,q⟩|k|k
  · have t' : v≠l := by
      intro b
      subst l
      rw [weak_rot L s t j] at k q
      exact p (unique_hole h f k q).2
    have j' : w≠z := by
      intro b
      subst z
      rw [weak_rot L s t j,weak_rot L t j s] at k q
      exact p (unique_hole h g k q).1
    exact ⟨l,z,t',j',k,q⟩
  · exact False.elim (no_triple h m d f g n y p e k)
  exact False.elim (no_triple h m d f g y n p.symm e k)

end Ternary.Killdeer
