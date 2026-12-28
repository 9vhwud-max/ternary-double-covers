import Ternary.LaplandSpokes

/-! Minimum edge budget with exactly one unreciprocated choice. -/
namespace Ternary.Goose
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

structure Sparse (L : List (Box 6)) : Prop where
  cov : Double L
  point : C L 0=0
  lines : C L 1=3
  edges : C L 2=11

variable {z : I} {F : I → I}

theorem exact_bill (r : Sparse L) (h : Charged L z F) (n : s≠t) :
    Quill.singles z F=1 ∧
    Xij L s t=2*(pick z F s t+pick z F t s)+spill z F s t+spill z F t s := by
  have p := Quill.reserve h n
  have q := h.budget s t
  obtain ⟨x,y⟩ := Quill.parity h
  have := r.edges
  unfold Birch.loss Birch.bill at p
  unfold Birch.bill at q
  omega

theorem pair_info (r : Sparse L) (h : Charged L z F) (s t : I) :
    (Xij L s t=3 → spill z F s t=1 ∨ spill z F t s=1) ∧
    (Xij L s t=4 → s≠z ∧ t≠z ∧ F s=t ∧ F t=s) := by
  by_cases n : s=t
  · simp [n,Xij]
  have a := (exact_bill r h n).2
  have m : pick z F s t ≤ 1 := by unfold pick; grind
  have k : pick z F t s ≤ 1 := by unfold pick; grind
  unfold spill at a ⊢
  refine ⟨by omega,fun v => ?_⟩
  have x : pick z F s t=1 := by omega
  have y : pick z F t s=1 := by omega
  unfold pick at x y
  grind

theorem two_entries (p : I → Nat) (n : i≠j) : p i+p j≤sumI p := by
  have k := sumI_mono (fun t => show p i*(if t=i then 1 else 0)+
      p j*(if t=j then 1 else 0) ≤ p t by
    by_cases b : t=i
    · simp [b,n]
    by_cases c : t=j
    · simp [c,n.symm]
    simp [b,c])
  rw [sumI_add,sumI_mul,sumI_mul,sumI_delta,sumI_delta,Nat.mul_one,Nat.mul_one] at k
  exact k

theorem one_spill (u : Quill.singles z F=1)
    (p : spill z F s t=1) (q : spill z F i j=1) : s=i ∧ t=j := by
  have a := sumI_ge (spill z F s) t
  have b := sumI_ge (spill z F i) j
  unfold Quill.singles at u
  by_cases y : s=i
  · subst i
    refine ⟨rfl,?_⟩
    apply Classical.byContradiction
    intro n
    have := two_entries (spill z F s) n
    have := sumI_ge (fun x => sumI (spill z F x)) s
    omega
  have w := two_entries (fun x => sumI (spill z F x)) y
  rw [u] at w
  omega

end Ternary.Goose
