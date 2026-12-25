import Ternary.AlbatrossOrder

/-! A short recursion for the possible pair counts in canonical order. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Sora (Hub)
open Finch (pairs5 triples5 edgeList faceList count12 count23)
open Zinc (Keeps Five)
variable {L : List (Box 5)} {s i j k l : Fin 5} {o : Fin 5 → Z}
open Wren (upto upto_use)

def range (n k : Nat) (f : Nat → Nat → Bool) :=
  upto (fun a => (a==1) || f a (n-a)) (min n k)

theorem through {n k a : Nat} {f : Nat → Nat → Bool}
    (x : range n k f=true) (u : a≠1) (v : a≤k) (w : a≤n) :
    f a (n-a)=true := by
  have r := upto_use (v:=a) x (by omega)
  simpa only [beq_eq_false_iff_ne.mpr u,Bool.false_or] using r

def choose (a b c n : Nat) (f : Nat → Nat → Bool) :=
  upto (fun d => !open4 a b c d || f d (n-d)) n

theorem choice {a b c d n : Nat} {f : Nat → Nat → Bool}
    (x : choose a b c n f=true) (o : open4 a b c d=true) (v : d≤n) :
    f d (n-d)=true := by
  have z := upto_use (v:=d) x v
  simpa only [o,Bool.not_true,Bool.false_or] using z

def pulse (p : Ten) (t : Nat) :=
  votesOK p && sorted p && Finch.solvent p t

def rank (p : Ten) := 1024*p.a+32*p.b+p.c
def can (c t a b u d : Nat) := decide (30≤c+2*t+2*(a+b+u+d))
def star (c t n : Nat) := decide
  (n≠1 ∧ 24≤c+2*t+2*n ∧ (n=0 ∨ 28≤c+2*t+2*n))

def fiscal (c t : Nat) (p : Ten) :=
  star c t (p.d+p.g+p.i+p.j) && can c t p.a p.b p.c p.d &&
  can c t p.a p.e p.f p.g && can c t p.b p.e p.h p.i && can c t p.c p.f p.h p.j

def pairSweep (lo hi c t : Nat) (f : Ten → Bool) :=
  range c c fun a n =>
  range n a fun b n =>
  range n b fun u n =>
  !decide (lo≤1024*a+32*b+u ∧ 1024*a+32*b+u<hi) ||
  range n b fun e n =>
  range n b fun r n =>
  range n a fun h n =>
  !star c t n ||
  choose a b u n fun d n =>
  !can c t a b u d ||
  choose a e r n fun g n =>
  !can c t a e r g ||
  choose b e h n fun i j =>
    let p : Ten := ⟨a,b,u,d,e,r,g,h,i,j⟩
    !can c t b e h i || !can c t u r h j || !open4 u r h j || !pulse p t || f p

set_option maxHeartbeats 3400000 in
theorem visit_pair {p : Ten} {lo hi c t : Nat} {f : Ten → Bool} (x : pairSweep lo hi c t f=true)
    (m : Spruce.mass p=c) (l : leading p=true) (z : doors p=true)
    (v : pulse p t=true) (w : p.a≠1 ∧ p.b≠1 ∧ p.c≠1 ∧ p.e≠1 ∧ p.f≠1 ∧ p.h≠1)
    (r : fiscal c t p=true) (pos : lo≤rank p ∧ rank p<hi) :
    f p=true := by
  obtain ⟨a,b,u,d,e,y,g,h,i,j⟩ := p
  simp only [doors,Bool.and_eq_true] at z
  obtain ⟨⟨⟨o1,o2⟩,o3⟩,o4⟩ := z
  unfold leading at l; have ln := of_decide_eq_true l
  simp only [fiscal,Bool.and_eq_true] at r
  obtain ⟨⟨⟨⟨u0,u1⟩,u2⟩,u3⟩,u4⟩ := r
  simp only [Spruce.mass,rank] at m w pos ln
  obtain ⟨ha,hb,hu,he,hy,hh⟩ := w
  unfold pairSweep at x
  have x := through x ha (by omega) (by omega)
  have x := through x hb (by omega) (by omega)
  have x := through x hu (by omega) (by omega)
  rw [decide_eq_true pos,Bool.not_true,Bool.false_or] at x
  have x := through x he (by omega) (by omega)
  have x := through x hy (by omega) (by omega)
  have x := through x hh (by omega) (by omega)
  have w0 : star c t (c-a-b-u-e-y-h)=true := by
    rw [show c-a-b-u-e-y-h=d+g+i+j by omega]; exact u0
  rw [w0,Bool.not_true,Bool.false_or] at x
  have x := choice x o1 (by omega)
  rw [u1,Bool.not_true,Bool.false_or] at x
  have x := choice x o2 (by omega)
  rw [u2,Bool.not_true,Bool.false_or] at x
  have x := choice x o3 (by omega)
  rw [show c-a-b-u-e-y-h-d-g-i=j by omega] at x
  simpa only [u3,u4,o4,v,Bool.not_true,Bool.false_or] using x

theorem visit_actual (H : Hub L s o) (fr : Five s i j k l)
    (r : sorted (pairs5 L i j k l s)=true)
    {lo hi c t : Nat} {f : Ten → Bool}
    (x : pairSweep lo hi c t f=true) (a : C L 2=c) (b : C L 3=t) (m : c≤16)
    (y : fiscal c t (pairs5 L i j k l s)=true)
    (pos : lo≤rank (pairs5 L i j k l s) ∧ rank (pairs5 L i j k l s)<hi) :
    f (pairs5 L i j k l s)=true := by
  have u := (Finch.mass_pairs L fr).trans a
  have v := Finch.screen H fr
  simp only [Finch.edgeTest,decide_eq_true_eq] at v
  obtain ⟨ha,hb,hc,hf,hh,_,_⟩ := v
  apply visit_pair x u (lead (by omega) r) (doors_ok H fr) _ _ y pos
  · unfold pulse
    rw [votes_ok H fr,← b,Finch.solvency H fr,r]; rfl
  · have ⟨_,_,_,_,_,_,_,jk,_⟩ := fr
    exact ⟨ha,hb,hc,Wren.no_lone_pair H.double (by rw [H.noPoints]; decide) jk
      (H.rest j fr.2.1.symm) (H.rest k fr.2.2.1.symm),hf,hh⟩

end Ternary.Albatross
