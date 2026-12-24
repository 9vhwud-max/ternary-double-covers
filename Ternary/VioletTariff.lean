import Ternary.VioletTrio

/-! A dual price for two entire families of parallel sections. -/
namespace Ternary.Violet
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

def good (q : Tint) (x : Box 6) (k : Nat) : Bool :=
  match q with
  | .side r _ => decide (bit x r=1)
  | .main r => decide (bit x r=1 ∨ 3 ≤ k)
  | .hub => false

def token (b : Bool) (t : Nat) :=
  if t=1 then (if b then 2 else 0) else (if b then 3 else 4)

def rate (q : Tint) (s t : I) (x : Box 6) :=
  token (good q x (pairs x - (bit x s + bit x t))) (bit x t)

def faceFee (q : Tint) (L : List (Box 6)) (s t : I) (u : Letter) :=
  total L (fun x => (axis x s).hit u * rate q s t x)

/-- A fee shared by six sections, with the same residual test in both orders. -/
theorem once (q : Tint) (s t : I) (x : Box 6) :
    (1+bit x s)*rate q s t x + (1+bit x t)*rate q t s x ≤ 8 := by
  unfold rate
  rw [Nat.add_comm (bit x t) (bit x s)]
  have h (j : I) : bit x j=0 ∨ bit x j=1 := by
    unfold bit; cases axis x j <;> simp [isPair]
  cases good q x (pairs x - (bit x s + bit x t)) <;>
    rcases h s with a|a <;> rcases h t with b|b <;> rw [a,b] <;> decide

theorem add_fee (q : Tint) (L : List (Box 6)) (s t : I) :
    faceFee q L s t 0 + faceFee q L s t 1 + faceFee q L s t 2 =
    total L (fun x => (1+bit x s)*rate q s t x) := by
  simp only [faceFee,← total_plus]
  apply congrArg (total L); funext x
  rw [← Nat.add_mul,← Nat.add_mul,side_mass]; rfl

theorem cost_pair (q : Tint) (L : List (Box 6)) (s t : I) :
    faceFee q L s t 0 + faceFee q L s t 1 + faceFee q L s t 2 +
    (faceFee q L t s 0 + faceFee q L t s 1 + faceFee q L t s 2) ≤ 8*L.length := by
  rw [add_fee,add_fee,← total_plus,← total_const]
  apply total_le; intro x _
  exact once q s t x

variable {L : List (Box 6)} {s t b c i j : I} {u v : Letter}

theorem Frame.fee_a (p : Frame L s u t b c i j) :
    faceFee (.side b c) L s t u = 112 :=
  p.cost (fun a b _ _ _ => token (decide (b=1)) a)

theorem Frame.fee_j (p : Frame L s u t b c i j) :
    faceFee (.main j) L s i u = 106 := by
  have k : ∀ x : Box 6, pairs x - (bit x s + bit x i) =
      bit x t+bit x b+bit x c+bit x j := by
    intro x; have := p.sep.mass x; omega
  simp only [faceFee,rate,k,good]
  exact p.cost (fun a b c i j => token (decide (j=1 ∨ 3 ≤ a+b+c+j)) i)

def need : Tint → Nat
  | .side _ _ => 112
  | .main _ => 106
  | .hub => 0

theorem Place.fee {q : Tint} (p : Place L s u t q) (n : q ≠ .hub) :
    faceFee q L s t u = need q := by
  cases p with
  | side g => exact g.fee_a
  | main g => exact g.fee_j
  | hub => contradiction

end Ternary.Violet
