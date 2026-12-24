import Ternary.KestrelResidue

/-! Six additional units of rear volume force seven bridges and then contradict divisibility by eight. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

theorem unpaid_six {A E : Letter → Nat} {m : Nat} (lo : 1≤m) (hi : m≤3)
    (d : ∀ i, A i ≤ 2 ∧ A i ≤ m ∧ m ≤ A i + 1)
    (p : ∀ i, ∃ k, A i + E i + 4*k=16) (q : sum3 A=2*m) :
    6 ≤ sum3 E := by
  have small (i) (z : m=1) : 3*A i ≤ E i := by
    have := d i; obtain ⟨k,y⟩ := p i; omega
  have big (i) (z : 2≤m) : 4 ≤ A i + E i := by
    have := d i; obtain ⟨k,y⟩ := p i; omega
  unfold sum3 at *
  by_cases e : m=1
  · have := small 0 e; have := small 1 e; have := small 2 e; omega
  have e2 : 2≤m := by omega
  have := big 0 e2; have := big 1 e2; have := big 2 e2; omega

theorem Pin.unpaid (p : Pin L o s t j u v w a b c) : 6 ≤ remainder L o s t j := by
  rw [← p.out_sum]
  have := p.caps
  have := (budget_R p.block).1
  have := p.small.forced
  exact unpaid_six (by omega) p.caps.1 p.share_bounds p.mod4 p.share_sum

theorem incompatibility {i j P C V X k : Nat}
    (p : P=i+j) (f : V=2*i+4*j+X) (r : X+4*P ≤ 4*C)
    (a : i ≤ 3) (b : j ≤ 4) (y : 6 ≤ X)
    (d : 32*C+V+128 ≤ 64*P) (v : 6+V+8*k=54) : False := by
  have g : P+2 ≤ C := by omega
  have z : P=7 := by omega
  have e : C=9 := by omega
  have n : 28 ≤ V ∧ V ≤ 30 := by omega
  omega

theorem Pin.impossible (p : Pin L o s t j u v w a b c) : False := by
  obtain ⟨b,f,r⟩ := budget_R p.block
  obtain ⟨k,y,_⟩ := stock_zero p.block
  rw [p.small.six] at y
  exact incompatibility b f r p.caps.1 p.caps.2 p.unpaid p.small.price y

theorem J_exclude (h : Block L o true s t j) : 81 ≤ L.length := by
  by_cases m : L.length≤80
  · obtain ⟨_,_,_,_,_,_,p⟩ := final_pin h m
    exact False.elim p.impossible
  omega

end Ternary.Kestrel
