import Ternary.ScoterLow

/-! Explicit rank lists for the compulsory high sections. -/
namespace Ternary.Scoter
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- Necessary lists only. No assertion that any row is realizable. -/
def Nine (a b c t e f : Nat) : Prop :=
  (a=0 ∧ b=3 ∧ c=8 ∧ t=16 ∧ e=10 ∧ f=5) ∨
  (a=0 ∧ b=3 ∧ c=8 ∧ t=18 ∧ e=7 ∧ f=6) ∨
  (a=0 ∧ b=3 ∧ c=10 ∧ t=13 ∧ e=11 ∧ f=5) ∨
  (a=0 ∧ b=3 ∧ c=8 ∧ t=20 ∧ e=4 ∧ f=7) ∨
  (a=0 ∧ b=3 ∧ c=10 ∧ t=15 ∧ e=8 ∧ f=6) ∨
  (a=0 ∧ b=3 ∧ c=12 ∧ t=10 ∧ e=12 ∧ f=5) ∨
  (a=0 ∧ b=5 ∧ c=7 ∧ t=14 ∧ e=11 ∧ f=5) ∨
  (a=2 ∧ b=0 ∧ c=11 ∧ t=13 ∧ e=11 ∧ f=5) ∨
  (a=2 ∧ b=2 ∧ c=6 ∧ t=17 ∧ e=10 ∧ f=5)

theorem high_ranks {a b c t e f : Nat} (low : Low a b c)
    (v : a+2*b+4*c+8*t+16*e+32*f=486)
    (m : a+b+c+t+e+f=42) (p : 5≤f)
    (q : 8*f+17*a+10*b+4*c≤118) : Nine a b c t e f := by
  rcases low with ⟨rfl,rfl,rfl|rfl|rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    simp [Nine] <;> omega

theorem nine {B : List (Box 5)} (h : Double B) (m : B.length=42)
    (hi : 130≤total B pairs) :
    Nine (C B 0) (C B 1) (C B 2) (C B 3) (C B 4) (C B 5) := by
  obtain ⟨r,s⟩ := low_high h m hi
  have := Chough.child h
  exact high_ranks r (vol5 h) ((size5 B).trans m) (by omega) s

theorem listed (h : Double L) (m : L.length=78) :
    ∃ i : I, ∃ v : Letter, let B := restrictList L i v; B.length=42 ∧ Nine (C B 0) (C B 1) (C B 2)
                            (C B 3) (C B 4) (C B 5) := by
  obtain ⟨i,v,k,p⟩ := find_hot h m
  exact ⟨i,v,k,nine (restrict_double h i v) k p⟩

end Ternary.Scoter
