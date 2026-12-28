import Ternary.PalmchatMove

/-! A bridge determines an actual unordered pair. -/
namespace Ternary.Palmchat
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}
def Joined (x : Box 6) (s t j : I) :=
  s≠t ∧ s≠j ∧ t≠j ∧ bit x t=1 ∧ bit x j=1

theorem pair_options (f : Frame L s u a b c t j) {x : Box 6}
    (p : x∈L) (r : outsideRank s x=2) (z : ht x s u=1) :
    Joined x s t j ∨ Joined x s a b := by
  have k := accepts f p
  rw [z,Nat.one_mul] at k
  have l := f.sep.mass x
  obtain ⟨sa,sb,_,st,sj,ab,_,_,_,_,_,_,_,_,tj,_⟩ := f.sep
  have := Kestrel.bits x t; have := Kestrel.bits x j
  have := Kestrel.bits x a; have := Kestrel.bits x b; have := Kestrel.bits x c
  unfold outsideRank at r
  unfold ban at k
  split at k
  next y =>
    rcases y with ⟨_,_,b⟩|⟨h,i,_⟩
    · exact Or.inl ⟨st,sj,tj,by omega,by omega⟩
    exact Or.inr ⟨sa,sb,ab,h,i⟩
  omega

theorem matching {x : Box 6} (f : Six s a b c t j)
    (r : outsideRank s x=2) (q : Joined x s t j) (p : Joined x s d e) :
    (d=t ∧ e=j) ∨ (d=j ∧ e=t) := by
  obtain ⟨_,_,_,l,y⟩ := q
  have z := f.mass x
  unfold outsideRank at r
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,g⟩ := f
  have test (k : I) (a₀ : s≠k) (p₀ : bit x k=1) : k=t ∨ k=j := by
    rcases g k with n|n|n|n|n|n
    · exact False.elim (a₀ n.symm)
    · rw [n] at p₀; omega
    · rw [n] at p₀; omega
    · rw [n] at p₀; omega
    · exact .inl n
    exact .inr n
  obtain ⟨o₀,o₁,o₂,o₃,o₄⟩ := p
  have := test d o₀ o₃
  have := test e o₁ o₄
  grind

end Ternary.Palmchat
