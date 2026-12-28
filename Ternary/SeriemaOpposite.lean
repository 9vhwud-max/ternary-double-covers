import Ternary.SeriemaErase

/-! Opposite collisions exclude full parents of the wrong colour. -/
namespace Ternary.Seriema
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}

theorem reaches_alpha (h : Double L) (d : Band L s t j α)
    (e : Six s t j a b c) (p : total L (ink a b l r)=2)
    {x : Box 6} (g : x∈L) (k : ink a b l r x=1) :
    ht x s α=1 := by
  have j₀ := ((reserve_alpha h d e l r).2 p).trans p.symm
  have z := Sora.flawless (by
    intro y _
    change ht y s α * _ ≤ _
    rcases hit_cases y s α with i|i <;> simp [i]) j₀ g
  change ht x s α * _ = _ at z
  simpa [k] using z

theorem no_full (h : Double L) (d : Band L s t j α) (e : Six s t j a b c)
    (p : total L (ink a b l r)=2) (n : l≠w ∨ r≠z)
    (q : cell L s t j α o ε (ink a b w z)=2)
    (j₀ : Kestrel.count L s t j 3 α o ε=2)
    (εy : ε≠y) {x : Box 6} (g : x∈L) (t₀ : ht x t o=1)
    (y₀ : ht x j y=0) (la : notch x a=l) (rb : notch x b=r)
    (k : pairs x=6) : False := by
  have ink₀ : ink a b l r x=1 := by simp [ink,shade,k,la,rb]
  have sx := reaches_alpha h d e p g ink₀
  obtain ⟨_,_,bj,bx⟩ := full_axes e k
  have jx : ht x j ε=1 := ((split_hits x j εy).2 bj).resolve_right (by omega)
  have ink₁ := Puffin.pure e q j₀ g sx t₀ jx bx
  obtain ⟨_,_,i,i'⟩ := ink_data (show ink a b w z x≠0 by omega)
  exact n.elim (fun f => f (la.symm.trans i)) (fun f => f (rb.symm.trans i'))

end Ternary.Seriema
