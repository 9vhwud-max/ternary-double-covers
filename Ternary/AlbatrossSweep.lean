import Ternary.AlbatrossCaps

/-! Traverse triples subject to the accumulated loss bound. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 3900000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Merlin (cost losses rows cut)

def tripleSweep (p : Ten) (t : Nat) (check : Ten → Ten → Bool) :=
  limited (min (cap0 p t) (cap3 p t)) (cost 1 p.e p.g p.i) t (fuel p t) fun h n r =>
  limited (min (cap1 p t) (cap4 p t)) (cost 0 p.b p.c p.h) n r fun d n r =>
  limited (min (cap0 p t-h) (cap4 p t-d)) (cost 0 p.e p.f p.h) n r fun g n r =>
  limited (min (cap1 p t-d) (cap2 p t)) (cost 1 p.c p.d p.j) n r fun f n r =>
  limited (min (cap3 p t-h) (cap4 p t-d-g)) (cost 0 p.a p.b p.e) n r fun a n r =>
  !decide (18≤0+4*p.e+2*(cut 3 p.g p.i h+cut 0 p.a p.b a+cut 0 p.f p.h g)) ||
  limited (min (cap2 p t-f) (cap4 p t-a-d-g)) (cost 0 p.a p.c p.f) n r fun b n r =>
  !decide (18≤0+4*p.c+2*(cut 3 p.d p.j f+cut 0 p.a p.f b+cut 0 p.b p.h d)) ||
  limited (min (cap2 p t-b-f) (cap3 p t-a-h)) (cost 1 p.a p.d p.g) n r fun c n r =>
  !decide (18≤0+4*p.a+2*(cut 3 p.d p.g c+cut 0 p.b p.e a+cut 0 p.c p.f b)) ||
  limited (min (cap1 p t-d-f) (cap3 p t-a-c-h)) (cost 1 p.b p.d p.i) n r fun e n r =>
  !decide ((18≤0+4*p.b+2*(cut 3 p.d p.i e+cut 0 p.a p.e a+cut 0 p.c p.h d)) ∧
    (18≤6+4*p.d+2*(cut 0 p.a p.g c+cut 0 p.b p.i e+cut 0 p.c p.j f))) ||
  limited (min (cap0 p t-g-h) (cap1 p t-d-e-f)) (cost 1 p.h p.i p.j) n r fun j n r =>
  let q : Ten := ⟨a,b,c,d,e,f,g,h,n,j⟩
  decide (r < cost 1 p.f p.g p.j n) || !rows p q || !allRows p q || check p q

theorem triple_use (p q : Ten) {t : Nat} {check : Ten → Ten → Bool}
    (ok : tripleSweep p t check=true) (n : Spruce.mass q=t)
    (left : Spruce.mass (losses p q)≤fuel p t) (r : rows p q=true)
    (all : allRows p q=true) : check p q=true := by
  have a0 : q.h+(q.d+(q.g+(q.f+(q.a+(q.b+(q.c+(q.e+(q.j+(q.i)))))))))=t := by
    unfold Spruce.mass at n; omega
  have b0 : cost 1 p.e p.g p.i q.h+(
    cost 0 p.b p.c p.h q.d+(
    cost 0 p.e p.f p.h q.g+(
    cost 1 p.c p.d p.j q.f+(
    cost 0 p.a p.b p.e q.a+(
    cost 0 p.a p.c p.f q.b+(
    cost 1 p.a p.d p.g q.c+(
    cost 1 p.b p.d p.i q.e+(
    cost 1 p.h p.i p.j q.j+(
    cost 1 p.f p.g p.j q.i))))))))) ≤ fuel p t := by
    simp only [Spruce.mass,losses] at left; omega
  obtain ⟨x0,x1,x2,x3,x4⟩ := bounds n all
  have rows_all := r
  unfold rows at rows_all
  obtain ⟨za,zb,zc,zd,ze,zf,zg,zh,zi,zj⟩ := of_decide_eq_true rows_all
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
  have u5 := pass u5 (decide_eq_true ze)
  obtain ⟨a6,b6,u6⟩ := take_step u5 a5 b5
    (Nat.le_min.mpr ⟨by omega, by omega⟩)
  have u6 := pass u6 (decide_eq_true zc)
  obtain ⟨a7,b7,u7⟩ := take_step u6 a6 b6
    (Nat.le_min.mpr ⟨by omega, by omega⟩)
  have u7 := pass u7 (decide_eq_true za)
  obtain ⟨a8,b8,u8⟩ := take_step u7 a7 b7
    (Nat.le_min.mpr ⟨by omega, by omega⟩)
  have u8 := pass u8 (decide_eq_true ⟨zb,zd⟩)
  obtain ⟨a9,b9,u9⟩ := take_step u8 a8 b8
    (Nat.le_min.mpr ⟨by omega, by omega⟩)
  simp only [← a9] at u9
  have m := decide_eq_false (Nat.not_lt_of_le b9)
  simpa only [m,r,all,Bool.not_true,Bool.false_or] using u9

end Ternary.Albatross
