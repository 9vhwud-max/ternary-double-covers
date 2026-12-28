import Ternary.TowheeSite

/-! Exactly two of the six colours occur twice. -/
namespace Ternary.Chiffchaff
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


variable {k o y : Letter}

/-- A colour used by two six-pair parents. -/
def repeatFee (L : List (Box 6)) (a b : I) (l r : Letter) :=
  if total L (ink a b l r)=2 then 1 else 0

theorem repeat_total (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c) :
    Kestrel.surface (repeatFee L a b)=2 := by
  have p (l r : Letter) : total L (ink a b l r) =
      Towhee.used L a b l r + repeatFee L a b l r := by
    have := (reserve_alpha h d e l r).1
    unfold repeatFee Towhee.used; split <;> split <;> omega
  have q := painted_total L a b
  simp only [p,Kestrel.sum_plus] at q
  obtain ⟨g,n,_⟩ := all_paid h m d f e
  unfold Kestrel.surface at n ⊢
  omega

theorem second_repeat (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c) (l r : Letter) :
    ∃ w z, (l≠w ∨ r≠z) ∧ total L (ink a b w z)=2 := by
  apply Classical.byContradiction
  intro p
  have q : Kestrel.surface (repeatFee L a b)≤1 := by
    apply at_most_one
    · intro i o; unfold repeatFee; split <;> decide
    intro i o x y z
    by_cases n : total L (ink a b i o)=2
    · by_cases y' : total L (ink a b x y)=2
      · have r₀ : ¬(l≠i ∨ r≠o) := fun g => p ⟨i,o,g,n⟩
        have r₁ : ¬(l≠x ∨ r≠y) := fun g => p ⟨x,y,g,y'⟩
        grind
      simp [repeatFee,y']
    simp [repeatFee,n]
  have := repeat_total h m d f e
  omega

theorem first_repeat (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c) :
    ∃ l r, total L (ink a b l r)=2 := by
  obtain ⟨l,r,_,n⟩ := second_repeat h m d f e 0 0
  exact ⟨l,r,n⟩

end Ternary.Chiffchaff
