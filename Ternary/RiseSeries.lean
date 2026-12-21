import Ternary.RiseLayers

/-! Symbolic evaluation of the last three coefficients of the layer recursions. -/
namespace Ternary.Active.Refine.Foot.Offset.Free.Rise
open Lower Chart SupportCode Joint Boost Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {D : List (Dual.Pair d)} {x : Window d}


def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n+n

def Pattern (F : Nat → Nat) (k a b c : Nat) :=
  ∀ t, t ≤ k → F t = if t = k then a else if t+1 = k then b else if t+2 = k then c else 0

private theorem lowRow {F : Nat → Nat} {k a b c : Nat} (h : Pattern F (k+1) a b c) :
    Pattern F k b c 0 := by
  intro t ht
  rw [h t (by omega)]; repeat' first | rfl | omega | split

theorem inside {F : Nat → Nat} {n t a b c : Nat} (h : Pattern F (t+n) a b c) :
    costWeight n F t = a+n*b+tri n*c := by
  induction n generalizing t a b c with
  | zero => simpa [costWeight,tri] using h t (by omega)
  | succ n ih =>
    rw [costWeight,ih (t:=t+1) (a:=a) (b:=b) (c:=c) (by rwa [show t+1+n=t+(n+1) by omega]),
      ih (lowRow h)]
    simp only [tri,Nat.add_mul,Nat.one_mul]; omega

theorem outside {F : Nat → Nat} {n t a b c : Nat} (h : Pattern F (t+n) a b c) :
    allWeight n F t = a+3*(n*b)+9*(tri n*c) := by
  induction n generalizing t a b c with
  | zero => simpa [allWeight,tri] using h t (by omega)
  | succ n ih =>
    rw [allWeight,ih (t:=t+1) (a:=a) (b:=b) (c:=c) (by rwa [show t+1+n=t+(n+1) by omega]),
      ih (lowRow h)]
    simp only [tri,Nat.add_mul,Nat.one_mul,Nat.mul_zero]; omega

def area (d t : Nat) := if d ≤ t+2 then 1 else 0
def border (d t : Nat) := if d = t+2 then 1 else 0
def raw (d k : Nat) := 2^k*costWeight (d-k) (tariff (area d) k) 0
def edgePrice (d k : Nat) := 2^k*costWeight (d-k)
  (fun t => 25200*border d t + border d (t+1)*Step.score k) 0
def beta (d : Nat) := 2*tri (d-1)-24

theorem lower_raw (L : List (Box d)) :
    total L (fun b => raw d (pairs b)) ≤ Boost.gain L + 6*(1+3*d+9*tri d) := by
  have h : Pattern (area d) (0+d) 1 1 1 := by
    intro t ht
    unfold area; repeat' first | omega | split
  have e := layers L (area d) (fun t => by unfold area; split <;> omega)
  rw [outside h] at e
  simpa [raw] using e

theorem upper_edge (cov : Double L) :
    453600 * tri d ≤ total L (fun b => edgePrice d (pairs b)) := by
  have h : Pattern (fun t => 50400*border d t) (0+d) 0 0 50400 := by
    intro t ht
    unfold border; dsimp only; repeat' first | omega | split
  have e := Step.layer (border d) cov
  rw [outside h] at e
  unfold edgePrice; omega

end Ternary.Active.Refine.Foot.Offset.Free.Rise
