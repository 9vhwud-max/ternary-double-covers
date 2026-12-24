import Ternary.AvocetEven

/-! Certificates keeping individual low ranks rather than only a cardinality bound. -/
namespace Ternary.Avocet
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Larch
set_option maxHeartbeats 24000000

variable {L : List (Box 9)}

def face (a b c t e k : Nat) :=
  a*(if k=0 then 1 else 0) + b*(if k=1 then 1 else 0) +
  c*(if k=2 then 1 else 0) + t*(if k=3 then 1 else 0) + e*(if k=4 then 1 else 0)

theorem face_sum (a b c t e : Nat) (L : List (Box 9)) :
    total L (fun x => face a b c t e (pairs x)) =
    a*C L 0 + b*C L 1 + c*C L 2 + t*C L 3 + e*C L 4 := by
  simp only [face,total_plus,total_scale,C]

theorem min_face (q : Quote 9) (m s a b c t e : Nat) (p : 0 < m)
    (r : m*s ≤ q.rhs)
    (u : ∀ i : Fin 10, q.fee i.val ≤ m*face a b c t e i.val) (h : Double L) :
    s ≤ a*C L 0 + b*C L 1 + c*C L 2 + t*C L 3 + e*C L 4 := by
  have y := total_le L (fun x => q.fee (pairs x)) (fun x => m*face a b c t e (pairs x))
    (fun x _ => u ⟨pairs x,Nat.lt_succ_of_le (pairs_le x)⟩)
  rw [total_scale,face_sum] at y
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans r (Nat.le_trans (q.valid L h) y)) p

def layer (w : List Nat) := (Quote.start (d:=9) (b:=0) (fun _ _ => Nat.zero_le _) 0).charge w

theorem sixth (h : Double L) :
    6804 ≤ 126*C L 0 + 140*C L 1 + 105*C L 2 + 66*C L 3 + 24*C L 4 :=
  min_face (layer [0,0,0,0,0,0,1]) 16800 6804 126 140 105 66 24 (by decide)
    (by decide +kernel) (by decide +kernel) h

theorem seventh (h : Double L) :
    972 ≤ 54*C L 0 + 52*C L 1 + 27*C L 2 + 9*C L 3 := by
  simpa using min_face (layer [0,0,0,0,0,0,0,1]) 16800 972 54 52 27 9 0 (by decide)
    (by decide +kernel) (by decide +kernel) h

theorem eighth (h : Double L) :
    162 ≤ 27*C L 0 + 22*C L 1 + 6*C L 2 := by
  simpa using min_face (layer [0,0,0,0,0,0,0,0,1]) 8400 162 27 22 6 0 0 (by decide)
    (by decide +kernel) (by decide +kernel) h

end Ternary.Avocet
