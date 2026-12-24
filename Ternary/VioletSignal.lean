import Ternary.VioletLeft

/-! An unambiguous label determined by the common four-face. -/
namespace Ternary.Violet
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

inductive Tint
  | hub
  | side (brother pivot : I)
  | main (brother : I)
deriving DecidableEq

def sees (f : Probe → Nat) (s t : I) : Tint → Prop
  | .hub => f wt0=2
  | .main j =>
    f wt0=0 ∧ f wt1=9 ∧ s≠j ∧ t≠j ∧ 6 ≤ f (col j) ∧
    ∀ r, s≠r → t≠r → 6 ≤ f (col r) → r=j
  | .side b c =>
    f wt0=0 ∧ (f wt1=3 ∨ f wt1=5) ∧ s≠b ∧ t≠b ∧ s≠c ∧ t≠c ∧ b≠c ∧
    f wt1 + 2*f (col b) = 9 ∧
    (∀ r, s≠r → t≠r → f wt1+2*f (col r)=9 → r=b) ∧
    f (two c) = f (elbow b c) ∧
    ∀ r, s≠r → t≠r → b≠r → f (two r) = f (elbow b r) → r=c

variable {f : Probe → Nat} {s t b c i j : I} {p q : Tint}

theorem agree (x : sees f s t p) (y : sees f t s q) : p=q := by
  cases p <;> cases q <;> simp only [sees] at x y
  · rfl
  · omega
  · omega
  · omega
  · obtain ⟨_,_,_,_,_,_,_,_,B,_,C⟩ := x
    obtain ⟨_,_,t',s',t'',s'',ne,g,_,k,_⟩ := y
    cases B _ s' t' g
    cases C _ s'' t'' ne k
    rfl
  · omega
  · omega
  · omega
  · obtain ⟨_,_,_,_,_,J⟩ := x
    obtain ⟨_,_,t',s',g,_⟩ := y
    cases J _ s' t' g
    rfl

end Ternary.Violet
