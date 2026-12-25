import Ternary.BitternCaps

/-! Finite search over the ten labelled triples, discounting used budget at each step. -/
namespace Ternary.Bittern
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
set_option maxHeartbeats 4200000
open Merlin (cost)
open Albatross (limited take_step)

def tripleSweep (p : Ten) (t : Nat) (check : Ten → Ten → Bool) :=
  limited (min (cap0 p t) (cap3 p t)) (cost 0 p.e p.g p.i) t (fuel p t) fun h n r =>
  limited (min (cap1 p t) (cap4 p t)) (cost 0 p.b p.c p.h) n r fun d n r =>
  limited (min (cap0 p t-h) (cap4 p t-d)) (cost 0 p.e p.f p.h) n r fun g n r =>
  limited (min (cap1 p t-d) (cap2 p t)) (cost 0 p.c p.d p.j) n r fun f n r =>
  limited (min (cap3 p t-h) (cap4 p t-d-g)) (cost 0 p.a p.b p.e) n r fun a n r =>
  limited (min (cap2 p t-f) (cap4 p t-a-d-g)) (cost 0 p.a p.c p.f) n r fun b n r =>
  limited (min (cap2 p t-b-f) (cap3 p t-a-h)) (cost 0 p.a p.d p.g) n r fun c n r =>
  limited (min (cap1 p t-d-f) (cap3 p t-a-c-h)) (cost 0 p.b p.d p.i) n r fun e n r =>
  limited (min (cap0 p t-g-h) (cap1 p t-d-e-f)) (cost 0 p.h p.i p.j) n r fun j n r =>
  let q : Ten := ⟨a,b,c,d,e,f,g,h,n,j⟩
  decide (r < cost 0 p.f p.g p.j n) || !allRows p q || check p q

theorem triple_use (p q : Ten) {t : Nat} {check : Ten → Ten → Bool}
    (ok : tripleSweep p t check=true) (n : Spruce.mass q=t)
    (left : Spruce.mass (losses p q)≤fuel p t)
    (all : allRows p q=true) : check p q=true := by
  have a0 : q.h+(q.d+(q.g+(q.f+(q.a+(q.b+(q.c+(q.e+(q.j+(q.i)))))))))=t := by
    unfold Spruce.mass at n; omega
  have b0 : cost 0 p.e p.g p.i q.h+(
    cost 0 p.b p.c p.h q.d+(
    cost 0 p.e p.f p.h q.g+(
    cost 0 p.c p.d p.j q.f+(
    cost 0 p.a p.b p.e q.a+(
    cost 0 p.a p.c p.f q.b+(
    cost 0 p.a p.d p.g q.c+(
    cost 0 p.b p.d p.i q.e+(
    cost 0 p.h p.i p.j q.j+(
    cost 0 p.f p.g p.j q.i))))))))) ≤ fuel p t := by
    simp only [Spruce.mass,losses] at left; omega
  obtain ⟨x0,x1,x2,x3,x4⟩ := bounds n all
  unfold tripleSweep at ok
  obtain ⟨a1,b1,u1⟩ := take_step ok a0 b0
    (Nat.le_min.mpr ⟨by omega, by omega⟩)
  obtain ⟨a2,b2,u2⟩ := take_step u1 a1 b1
    (Nat.le_min.mpr ⟨by omega, by omega⟩)
  obtain ⟨a3,b3,u3⟩ := take_step u2 a2 b2
    (Nat.le_min.mpr ⟨by omega, by omega⟩)
  obtain ⟨a4,b4,u4⟩ := take_step u3 a3 b3
    (Nat.le_min.mpr ⟨by omega, by omega⟩)
  obtain ⟨a5,b5,u5⟩ := take_step u4 a4 b4
    (Nat.le_min.mpr ⟨by omega, by omega⟩)
  obtain ⟨a6,b6,u6⟩ := take_step u5 a5 b5
    (Nat.le_min.mpr ⟨by omega, by omega⟩)
  obtain ⟨a7,b7,u7⟩ := take_step u6 a6 b6
    (Nat.le_min.mpr ⟨by omega, by omega⟩)
  obtain ⟨a8,b8,u8⟩ := take_step u7 a7 b7
    (Nat.le_min.mpr ⟨by omega, by omega⟩)
  obtain ⟨a9,b9,u9⟩ := take_step u8 a8 b8
    (Nat.le_min.mpr ⟨by omega, by omega⟩)
  simp only [← a9] at u9
  have m := decide_eq_false (Nat.not_lt_of_le b9)
  simpa only [m,all,Bool.not_true,Bool.false_or] using u9

end Ternary.Bittern
