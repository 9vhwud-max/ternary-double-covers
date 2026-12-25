import Ternary.CurlewFive

/-! The two line patterns at five lines and a ray criterion. -/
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
theorem frame_at (rs : r≠s) : ∃ i j a b, Frame r s i j a b := by
  have u : ∀ r s : Fin 6, ∃ i j, r≠i ∧ s≠i ∧ r≠j ∧ s≠j ∧ i≠j := by decide +kernel
  obtain ⟨i,j,ri,si,rj,sj,ij⟩ := u r s
  obtain ⟨a,b,f⟩ := complete rs ri si rj sj ij
  exact ⟨i,j,a,b,f⟩

theorem frame_one (r : Fin 6) : ∃ s i j a b, Frame r s i j a b := by
  obtain ⟨s,rs⟩ := (show ∀ r : Fin 6, ∃ s, r≠s by decide +kernel) r
  exact ⟨s,frame_at rs⟩

structure Split (A : List (Box 6)) (r s : Fin 6) : Prop where
  rs : r≠s
  left : Xi A r=2
  right : Xi A s=3
  blank : ∀ i, r≠i → s≠i → Xi A i=0

theorem shapes (h : Double A) (a : C A 0=0) (b : C A 1=5) :
    (∃ r, Xi A r=5) ∨ ∃ r s, Split A r s := by
  obtain ⟨s,odd⟩ := find_odd (Xi A) (by rw [sum_Xi,b])
  have := Xi_no_one h a s
  have := not_penultimate h a s
  by_cases t : Xi A s=5
  · exact .inl ⟨s,t⟩
  have u : Xi A s=3 := by omega
  have p : ∃ r, r≠s ∧ Xi A r≠0 := by
    apply Classical.byContradiction; intro no
    have x : Xi A = fun j => if j=s then Xi A s else 0 := by
      funext j; by_cases e : j=s
      · simp [e]
      rw [ite_eq_right e]
      exact Classical.byContradiction fun a => no ⟨j,e,a⟩
    have y := sum_Xi A; rw [x,single] at y; omega
  obtain ⟨r,rs,y⟩ := p
  have := Xi_no_one h a r
  have q := sum_two_le (Xi A) rs; rw [sum_Xi] at q
  refine .inr ⟨r,s,rs,by omega,u,?_⟩
  intro i ri si
  have q := sum_three_le (Xi A) rs ri si; rw [sum_Xi] at q; omega

theorem ray (h : Double A) (a : C A 0=0) (b : C A 1=5)
    (y : Xi A r=2 ∨ Xi A r=5) (z : Xi A i=0) (p : spoke A i=2) :
    Xij A r i=2 := by
  rw [Xij_symm]
  have := sp A i r
  have := (pins h a z (by omega)).mod r
  omega

theorem hub (A : List (Box 6)) (f : Frame r s i j a b) :
    spoke A r = Xij A r s+Xij A r i+Xij A r j+Xij A r a+Xij A r b := by
  rw [spoke,f.sum,diag,Nat.zero_add]

end Ternary.Curlew
