import Ternary.CurlewPrices

/-! With twelve pairs, nine triples cannot support five lines. -/
namespace Ternary.Curlew
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Egret Stilt
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
theorem twelve_pairs (h : Double A) (e : C A 0=0) (l : C A 1=5)
    (c : C A 2=12) : 11≤C A 3 := by
  have sheet5 (i) := sheet h e i
  simp only [l,c] at sheet5
  have blank (r i) (y : Xi A r=2 ∨ Xi A r=5) (z : Xi A i=0) :
      9≤dues A i ∧ (dues A i=9 → Xij A r i=2) := by
    have g := sheet5 i
    rw [z] at g
    have q := g.zero
    refine ⟨by omega,fun x => ray h e l y z ?_⟩
    have := q.2.2 (by omega); omega
  have vol := mod32 h
  have fee := sum_dues A
  rcases shapes h e l with ⟨r,y⟩|⟨r,s,T⟩
  · have u := sheet5 r
    rw [y] at u
    have := u.room; have := fifth u (.inr rfl)
    have p (i) : 20+spoke A r*(if i=r then 1 else 0) ≤
        2*dues A i+Xij A r i+15*(if i=r then 1 else 0) := by
      by_cases t : i=r
      · subst i; rw [ite_eq_left rfl,diag]; omega
      have x := blank r i (.inr y) (alone A (s:=r) (by omega) i t)
      rw [ite_eq_right t]; omega
    have q := sumI_mono p
    have q' : sumI (Xij A r)=spoke A r := rfl
    rw [sumI_add,Wagtail.p_one,sumI_mul,sumI_delta,sumI_add,sumI_add,sumI_mul,
      sumI_mul,sumI_delta,q',fee] at q
    omega
  obtain ⟨i,j,a,b,f⟩ := frame_at T.rs
  have x := sheet5 r; have y := sheet5 s
  rw [T.left] at x
  rw [T.right] at y
  have := second x (.inr rfl)
  have := third_step y (.inr rfl)
  have := blank r i (.inl T.left) (T.blank i f.ri f.si)
  have := blank r j (.inl T.left) (T.blank j f.rj f.sj)
  have := blank r a (.inl T.left) (T.blank a f.ra f.sa)
  have := blank r b (.inl T.left) (T.blank b f.rb f.sb)
  have := union A T.rs; have := hub A f
  rw [f.sum] at fee
  omega

end Ternary.Curlew
