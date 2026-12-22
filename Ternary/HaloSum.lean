import Ternary.HaloGraph

/-! Global, width-free shortfall bounds for any prefix. -/
namespace Ternary.Halo
open Lower DawnMix EmberPattern FlarePick GaleTie HaloClip CometInd
set_option maxHeartbeats 2300000
variable {d : Nat} {A M : List (Box (d+3))} {u v w : Axis d}

noncomputable def pairsOn (A : List (Box (d+3))) (u v w : Axis d) :=
  tri fun j => tri fun k => edges (group A u v w j k)

def members (A : List (Box (d+3))) (u v w : Axis d) :=
  tri fun j => tri fun k => (group A u v w j k).length

noncomputable def intersections (A : List (Box (d+3))) :=
  pairsOn A first second third + pairsOn A second third first + pairsOn A third first second

def population (A : List (Box (d+3))) :=
  members A first second third + members A second third first + members A third first second

private theorem add3 {r : I → Nat} {a b : I → Nat} {t : Nat}
    (h : ∀ j, 3*r j ≤ t*(a j+b j)) :
    3*tri r ≤ t*(tri a + tri b) := by
  have := h 0;have := h 1;have := h 2
  simp only [tri,Nat.mul_add] at *;omega

private theorem add3' {r a : I → Nat} {t : Nat}
    (h : ∀ j, 3*r j ≤ t*a j) : 3*tri r ≤ t*tri a := by
  have := h 0;have := h 1;have := h 2
  simp only [tri,Nat.mul_add] at *;omega

private theorem commute (f : I → Window d → Nat) :
    census 1 1 (fun x => tri (fun j => f j x)) = tri (fun j => census 1 1 (f j)) := by
  simp only [tri,census_add]

theorem direction (h : pointwise A M u v w) :
    3*census 1 1 (fun x => darkSum A u v w (tailVol x)) ≤ 2^d*pairsOn A u v w ∧
    3*census 1 1 (fun x => charge A u v w (tailVol x)) ≤
      2^d*(members A u v w + pairsOn A u v w) := by
  unfold darkSum charge members pairsOn
  rw [commute,commute]
  constructor
  · apply add3';intro j
    change 3*census 1 1 (fun x => tri (fun k => dark A u v w (tailVol x) j k)) ≤ _
    rw [commute];apply add3';intro k;exact (graph h j k).1
  apply add3;intro j
  change 3*census 1 1 (fun x => tri (fun k => z A u v w (tailVol x) j k)) ≤ _
  rw [commute];apply add3;intro k;exact (graph h j k).2

theorem invoice (h : Mixed A M) :
    3*coldRisk A ≤ 2^d*intersections A ∧
    3*risk A ≤ 2^d*(population A + intersections A) := by
  have p := atPoint h
  have a := direction p
  have b := direction (fun t => turn (p t))
  have c := direction (fun t => turn (turn (p t)))
  unfold coldRisk darkTotal risk events faults population intersections
  simp only [Nat.mul_add,census_add] at *
  omega

theorem widthFree (h : Mixed A M) :
    9*Gale.shortage A M ≤ 2^d*intersections A ∧
    priceGap A M ≤ 2*2^d*(population A + intersections A) ∧
    81*2^d + 2*alpha A ≤ 12*(A.length+M.length) + intersections A := by
  have g := invoice h
  have s := shortage h
  have p := (arbitrary h).2
  rw [show 4^d = 2^d*2^d by rw [←Nat.mul_pow]] at s
  rw [Nat.mul_assoc 2]
  refine ⟨by omega,by omega,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  grind

theorem fewEdges (lo : Floor (d+2)) (h : Mixed A M) (big : 65536 ≤ d)
    (few : intersections A ≤ 9*2^d) : 63*2^d ≤ 8*(A.length+M.length) := by
  apply anyPrefix lo h big
  have a := Nat.le_trans (widthFree h).1 (Nat.mul_le_mul_left _ few)
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]]
  grind

theorem jointLimit (lo : Floor (d+2)) (h : Mixed A M) (big : 5000000 ≤ d)
    (few : 8*(population A + intersections A) ≤ 2^d) :
    159*2^(d+3) < 160*(A.length+M.length) := by
  apply beyondPrice lo h big
  have a := (widthFree h).2.1
  have := Nat.mul_le_mul_left (2^d) few
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]]
  grind

theorem settle (h : Mixed A M) (pay : 15*2^d + intersections A ≤ 2*alpha A) :
    2^(d+3) ≤ A.length + M.length := by
  have := (widthFree h).2.2
  rw [Nat.pow_add];omega

end Ternary.Halo
