import Ternary.CitrinePeel

/-! The removed rows are now unambiguous and private exits persist. -/
namespace Ternary.Citrine
open Lower Chart
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

open scoped Classical
open Desertlark Fantailshrike Longbill Crowtit Hawkowl Torrentduck Shortwing Coalcrest
variable {d : Nat} {x y z : Window d} {s : Cut} {q : Window d}
variable {α : Type} {t : Window d → α} {a b : α} {P : List α}
variable {f : Window d → Int} {G E B : Window d → Prop}
def less (G : Window d → Prop) (y : Window d) (v : Window d) := G v ∧ v≠y

def keep (B : Window d → Prop) (q y z : Window d) := B z ∧ ¬ Step q z y

theorem shrink {D H : Window d → Prop}
    (c : ∀ z, D z → B z) (m : ∀ y, H y → G y)
    (a : Extra q G E B t) : Extra q H E D t := by
  intro y i
  have monotone (z) (l : Private q G E t y z) : Private q H E t y z :=
    ⟨l.1,⟨l.2.1.1,i⟩,fun v j => l.2.2 _ ⟨j.1,m v j.2⟩⟩
  obtain ⟨⟨z,l⟩,r⟩ := a _ (m _ i)
  refine ⟨⟨z,monotone _ l⟩,?_⟩
  rintro ⟨w,j,k⟩
  obtain ⟨u,v,e,p,b⟩ := r ⟨w,c w j,k⟩
  exact ⟨u,v,e,monotone _ p,monotone _ b⟩

theorem narrow {H : Window d → Prop} (m : ∀ y, H y → G y)
    (v : Two G q z) : Two H q z := by
  intro y u i j e w b
  exact v _ _ ⟨i.1,m _ i.2⟩ ⟨j.1,m _ j.2⟩ e w ⟨b.1,m _ b.2⟩

theorem quiet (m : G y) (n : ∀ z, B z → Two G q z)
    (w : ∀ z, ¬E z → ¬B z → Clear G q t z) (z : Window d)
    (e : ¬ E z) (b : ¬ keep B q y z) : Clear (less G y) q t z := by
  intro v u i j
  have l : Notice G q z v := ⟨i.1,i.2.1⟩
  have r : Notice G q z u := ⟨j.1,j.2.1⟩
  by_cases k : B z
  · have s : Step q z y := Classical.byContradiction fun h => b ⟨k,h⟩
    exact congrArg t ((n z k v y l ⟨s,m⟩ i.2.2 u r).resolve_right j.2.2).symm
  exact w z e k _ _ l r

end Ternary.Citrine
