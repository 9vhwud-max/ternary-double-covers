import Ternary.SeriemaBoth

/-! Nonnegative prices for six front flags and a rear rank. -/
namespace Ternary.Puffbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}

/-- Charges as functions of rear rank. The transverse minimum
distinguishes the high entries with two transverse singletons. -/
def billS (r : Nat) := if r=1 then 2340 else if r=2 then 2268 else 2016
def billT (s j r : Nat) := if r=0 then 288 else if r=1 then 2244 else
  if r=2 ∨ (s=0 ∧ j=0) then 2304 else 576

def spareS (r : Nat) := if r=0 then 432 else if r=2 then 252 else 288
def spareT (r : Nat) := if r=1 then 288 else if r=2 then 504 else 576
def meetAll (r : Nat) := if r=0 then 144 else if r=3 then 288 else 0
def meetOne (r : Nat) := if r=0 then 432 else if r=3 then 288 else 0

def basic (k : Nat) := if k=0 then 33 else if k=1 then 22 else if k=2 then 12 else 0
def pointLine (k : Nat) := if k=0 then 3 else if k=1 then 2 else 0
def massLow (r : Nat) := if r=3 then 0 else 2^r

/-- Cost of an escaping tip, and the resulting two-direction cost. -/
def edgeE (S A T V J r : Nat) := if S=0 ∧ A=0 ∧ T=1 ∧ V=0 ∧ J=0 ∧ r=3 then 1 else 0
def edgeM (S A T V J Y r : Nat) :=
  edgeE S A T V J r * (1-Y) + edgeE S A J Y T r * (1-V)

def demandD (A T V J Y r : Nat) :=
  A * min (1+T-V) (1+J-Y) * massLow r

def admit (S A T V J Y r : Nat) : Prop :=
  S≤1 ∧ A≤1 ∧ T≤1 ∧ V≤1 ∧ J≤1 ∧ Y≤1 ∧ r≤3 ∧
  (0<1+S-A → (r=0 → T=1 ∧ J=1) ∧ (r=1 ∨ r=2 → T=0 ∧ J=0 ∧ V=0)) ∧
  (V=1 → (r=0 → S=1 ∧ J=1) ∧ (r=1 ∨ r=2 → S=0 ∧ J=0 ∧ 1+S-A=0))

def lower (S A T V J Y r k : Nat) :=
  576*r+42*basic k+1728*(A+J+edgeE S A T V J r)+576*Y+
  210*((1+T-V)*pointLine (k-T))+80*((1+J-Y)*pointLine (k-J))+
  288*edgeM S A T V J Y r+144*demandD A T V J Y r+
  (1+S-A)*billS r+V*billT S J r+(1+S-A)*(V*(Y*meetOne r))

def upper (S A T V _J Y r k : Nat) :=
  5760+1728*((if k=6 then 1 else 0)+(if T=0 ∧ k=5 then 1 else 0))+
  (1+S-A)*(Y*spareS r)+V*(Y*spareT r)+(1+S-A)*(V*meetAll r)

end Ternary.Puffbird
