import Ternary.GoldfinchColumn

/-! A split of the two transverse rank-two ledgers into nine distinct low occurrences. -/
namespace Ternary.Goldfinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem three_independent (h : Double L) (a₀ : C L 0=0) (b₀ : C L 1=3)
    (d : Band L s t j α) (f : Slot L true t j s v)
    (g : Slot L true j s t w) (e : Six s t j a b c) :
    3≤total L (N s t j) := by
  obtain ⟨u,n⟩ := any_other α
  have r : C L 1≤total L (N s t j)+Xi L s+Xi L t+Xi L j := by
    simp only [C,Xi,← total_plus]
    apply total_le
    intro x _
    have z := combine e x
    change (if pairs x=1 then 1 else 0) ≤ N s t j x +
      (if pairs x=1 then bit x s else 0)+(if pairs x=1 then bit x t else 0)+
        (if pairs x=1 then bit x j else 0)
    unfold N firstFee
    simp only [front] at *
    grind
  rw [b₀,no_line h a₀ b₀ (d u n) e,no_line h a₀ b₀ f (cycleSix e),
    no_line h a₀ b₀ g (cycleSix (cycleSix e))] at r
  omega

theorem move_edge (d : Band L s t j α) (e : Six s t j a b c) (n : t≠j) :
    nPair L t 2+nPair L j 2+total L (N s t j) ≤
      total L (B s t j 1)+Xij L t j+Xij L j t := by
  simp only [nPair,Xij,n,n.symm,ite_false,← total_plus]
  apply total_le
  intro x p
  have := valid_entry d e p
  have := combine e x
  change Chough.bar t 2 x + Chough.bar j 2 x + N s t j x ≤ B s t j 1 x +
      (if pairs x=2 then bit x t * bit x j else 0)+
      (if pairs x=2 then bit x j * bit x t else 0)
  unfold Chough.bar N B firstFee lowFee
  simp only [Valid,front] at *
  rcases flag_alt x t with i|i <;> rcases flag_alt x j with k|k <;>
    simp only [i,k] at * <;> grind

theorem nine (h : Double L) (a₀ : C L 0=0) (b₀ : C L 1=3)
    (d : Band L s t j α) (f : Slot L true t j s v)
    (g : Slot L true j s t w) (e : Six s t j a b c) :
    9≤total L (B s t j 1) := by
  have t₀ := no_line h a₀ b₀ f (cycleSix e)
  have j₀ := no_line h a₀ b₀ g (cycleSix (cycleSix e))
  have n : t≠j := e.2.2.2.2.2.1
  obtain ⟨a',b',c',f'⟩ := g.swap
  have := three_fresh h a₀ b₀ t₀ n g.swap (J_order f'.sep)
  have := three_fresh h a₀ b₀ j₀ n.symm f (cycleSix e)
  have := move_edge d e n
  have := three_independent h a₀ b₀ d f g e
  omega

end Ternary.Goldfinch
