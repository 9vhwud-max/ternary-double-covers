import Ternary.GuillemotBalance

/-! The common core cannot pay for two doubled directions. -/
namespace Ternary.Guillemot
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- The three indicated axes are charged together. -/
theorem combined (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (e : Six s t j a b c) :
    373≤depth L s+depth L t+depth L j ∧ C L 5+2*C L 6≤30 := by
  have y := mark_five h (by omega)
  rw [e.sum] at y
  have := count_cost h s; have := count_cost h t; have := count_cost h j
  have p : 373≤depth L s+depth L t+depth L j := by omega
  have r := raised h d e
  have z := widths e L
  have f : 751≤Skylark.W L := (floor751 h (by omega)).1
  have w := (Chough.limit h).1
  unfold account at w
  refine ⟨p,?_⟩
  by_cases l : 8≤C L 6 <;> omega

theorem reject (h : Double L) (m : L.length=78)
    (d : Band L s t j α) (f : Band L t j s β) : False := by
  obtain ⟨v,n⟩ := any_other β
  obtain ⟨u,r⟩ := any_other α
  obtain ⟨a,b,c,y⟩ := d u r
  have e := J_order y.sep
  obtain ⟨w,z⟩ := combined h m d e
  have q := balance d f e
  have k := core_bound h d (f v n) e
  have g : total L (small s t j)≤5 := by omega
  have j' := four_holes h d f (by omega) e
  omega

theorem labels (h : Double L) (m : L.length=78) (s2 : many L s=2) (t2 : many L t=2)
    (st : s≠t) : ∃ j α β, Band L s t j α ∧ Band L t j s β := by
  obtain ⟨u,p⟩ := (count_axis L s).2.2 (by omega)
  obtain ⟨v,k⟩ := (count_axis L t).2.2 (by omega)
  obtain ⟨a,b,c,i,j,f⟩ := frame_of_minimum h p
  have q : ∃ r, Slot L true s t r u := by
    rcases orientation h m (by omega) f st ⟨v,k⟩ with e|e
    · rw [e]; exact ⟨j,a,b,c,f⟩
    rw [e]; exact ⟨i,a,b,c,f.ij⟩
  obtain ⟨r,g⟩ := q
  obtain ⟨α,x⟩ := has_skip s2
  obtain ⟨β,y⟩ := has_skip t2
  exact ⟨r,α,β,fun w n => ((g.across h k).swap.across h (x w n)).swap,
    fun w n => g.across h (y w n)⟩

theorem only_one (h : Double L) (m : L.length=78) (s2 : 2≤many L s)
    (t2 : 2≤many L t) : s=t := by
  by_cases e : s=t
  · exact e
  have := Grouse.two h m s
  have := Grouse.two h m t
  obtain ⟨_,_,_,d,f⟩ := labels h m (by omega) (by omega) e
  exact False.elim (reject h m d f)

end Ternary.Guillemot
