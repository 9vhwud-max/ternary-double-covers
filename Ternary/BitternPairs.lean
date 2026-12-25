import Ternary.BitternSweep

/-! Enumerate only possible pairs in maximal order. -/
namespace Ternary.Bittern
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Albatross (range through sorted open4 doors leading rank pass)

def pairSweep (lo hi c t : Nat) (f : Ten → Bool) :=
  range c c fun a n =>
  !decide (3≤a) ||
  range n a fun b n =>
  range n b fun u n =>
  !decide (lo≤1024*a+32*b+u ∧ 1024*a+32*b+u<hi) ||
  range n u fun d n =>
  range n b fun e n =>
  range n b fun r n =>
  range n b fun g n =>
  !open4 a e r g ||
  range n a fun h n =>
  range n a fun i j =>
    let p : Ten := ⟨a,b,u,d,e,r,g,h,i,j⟩
    !decide (j≤a ∧ j≠1) || !open4 b e h i || !open4 u r h j ||
    !open4 d g i j || !sorted p || !solvent p t || f p

set_option maxHeartbeats 3600000 in
theorem visit {p : Ten} {lo hi c t : Nat} {f : Ten → Bool} (x : pairSweep lo hi c t f=true)
    (m : Spruce.mass p=c) (l : leading p=true) (v : front p)
    (z : doors p=true) (z' : open4 p.d p.g p.i p.j=true)
    (w : noOne p) (r : sorted p=true) (s : solvent p t=true)
    (pos : lo≤rank p ∧ rank p<hi) : f p=true := by
  obtain ⟨a,b,u,d,e,y,g,h,i,j⟩ := p
  simp only [doors,Bool.and_eq_true] at z
  obtain ⟨⟨⟨o1,o2⟩,o3⟩,o4⟩ := z
  unfold leading at l; have ln := of_decide_eq_true l
  simp only [Spruce.mass,rank,front,noOne] at m w pos ln v
  obtain ⟨ha,hb,hu,hd,he,hy,hg,hh,hi₁,hj⟩ := w
  have big : 3≤a := by
    have z := of_decide_eq_true o1
    omega
  have jj : j≤a ∧ j≠1 := ⟨v.2.2.2,hj⟩
  unfold pairSweep at x
  have x := through x ha (by omega) (by omega)
  have x := pass x (decide_eq_true big)
  have x := through x hb (by omega) (by omega)
  have x := through x hu (by omega) (by omega)
  have x := pass x (decide_eq_true pos)
  have x := through x hd (by omega) (by omega)
  have x := through x he (by omega) (by omega)
  have x := through x hy (by omega) (by omega)
  have x := through x hg (by omega) (by omega)
  have x := pass x o2
  have x := through x hh (by omega) (by omega)
  have x := through x hi₁ (by omega) (by omega)
  rw [show c-a-b-u-d-e-y-g-h-i=j by omega] at x
  simpa only [decide_eq_true jj,o3,o4,z',r,s,Bool.not_true,Bool.false_or] using x

end Ternary.Bittern
