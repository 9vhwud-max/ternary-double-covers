import Ternary.FlareLine

/-! A subadditive bound covering both branches of the local test.
The second residue of a box is invisible along a pair side. -/
namespace Ternary.Flare
open Lower Chart DawnMix EmberPattern
set_option maxHeartbeats 2000000

def norm (R : Array3) := max (lines R + lines (EmberPattern.flip R)) (2*odds R)
def block (s t u : Side) (n : Nat) : Array3 :=
  fun i j k => s.hit i * t.hit j * u.hit k * n
def flag (s : Side) := 2 - size s
def load (s t u : Side) (n : Nat) :=
  size s * size t * size u * ((flag s + flag t)*fuel n + (2-(flag s + flag t))*(n%2))

theorem sub (P R : Array3) :
    norm (fun i j k => P i j k + R i j k) ≤ norm P + norm R := by
  have a (F G : Array3) :
      lines (fun i j k => F i j k + G i j k) ≤ lines F + lines G := by
    have g (j : I) : row (fun i j k => F i j k + G i j k) j ≤ row F j + row G j := by
      have t (k) : fuel (tri fun i => F i j k + G i j k) ≤
          fuel (tri fun i => F i j k) + fuel (tri fun i => G i j k) := by
        have e : tri (fun i => F i j k + G i j k) =
            tri (fun i => F i j k) + tri (fun i => G i j k) := by simp only [tri];omega
        rw [e];exact fuelAdd _ _
      have := t 0;have := t 1;have := t 2
      simp only [row,tri] at *;omega
    have := g 0;have := g 1;have := g 2
    simp only [lines,tri] at *;omega
  have o : odds (fun i j k => P i j k + R i j k) ≤ odds P + odds R := by
    rw [odds,odds,odds,←cubeAdd]
    apply monotone;intro i j k;omega
  have := a P R
  have h : lines (EmberPattern.flip (fun i j k => P i j k + R i j k)) ≤
      lines (EmberPattern.flip P) + lines (EmberPattern.flip R) := a _ _
  unfold norm;omega

theorem sizes (s : Side) : size s = 1 ∨ size s = 2 := by
  cases s with
  | one i | omitOne i => revert i;decide

private theorem hitBit (s : Side) (i : I) : s.hit i = 0 ∨ s.hit i = 1 := by
  cases s with
  | one a | omitOne a => revert a i;decide

theorem lineBlock (s t u : Side) (n : Nat) :
    lines (block s t u n) = size t * size u * fuel (size s * n) := by
  have e (j k : I) : fuel (tri fun i => block s t u n i j k) =
      t.hit j * u.hit k * fuel (size s*n) := by
    rcases hitBit t j with a|a <;> rcases hitBit u k with b|b <;>
      simp [block,a,b,size,tri,Nat.add_mul,show fuel 0 = 0 by rfl]
  unfold lines row
  simp only [e]
  unfold size tri
  grind

theorem oddBlock (s t u : Side) (n : Nat) :
    odds (block s t u n) = size s * size t * size u * (n%2) := by
  have e (i j k : I) : block s t u n i j k % 2 =
      s.hit i * t.hit j * u.hit k * (n%2) := by
    rcases hitBit s i with a|a <;> rcases hitBit t j with b|b <;> rcases hitBit u k with c|c <;>
      simp [block,a,b,c]
  simp only [odds,cube,e]
  unfold size tri
  grind

theorem normBlock (s t u : Side) (n : Nat) :
    norm (block s t u n) = load s t u n := by
  have e : EmberPattern.flip (block s t u n) = block t s u n := by
    funext i j k
    simp only [EmberPattern.flip,block]
    rw [Nat.mul_comm (s.hit j)]
  have p : fuel (2*n) = n%2 := by unfold fuel;split <;> omega
  have g : (n%2 = 1 ∧ fuel n = 1) ∨ n%2 = 0 := by unfold fuel;split <;> omega
  rw [norm,e,oddBlock,lineBlock,lineBlock,load,flag,flag]
  rcases sizes s with a|a <;> rcases sizes t with b|b <;> rcases sizes u with c|c <;>
    simp only [a,b,c,Nat.one_mul,p] <;> omega

end Ternary.Flare
