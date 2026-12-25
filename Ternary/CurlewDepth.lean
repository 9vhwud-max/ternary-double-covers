import Ternary.CurlewPayment

/-! Every blank now requires at least three incident pairs. -/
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
theorem frame_next (rs : r≠s) (ri : r≠i) (si : s≠i) :
    ∃ j a b, Frame r s i j a b := by
  have u : ∀ r s i : Fin 6, ∃ j, r≠j ∧ s≠j ∧ i≠j := by decide +kernel
  obtain ⟨j,rj,sj,ij⟩ := u r s i
  obtain ⟨a,b,f⟩ := complete rs ri si rj sj ij
  exact ⟨j,a,b,f⟩

theorem Split.frame (F : Split A r s) (z : Xi A i=0) :
    ∃ j a b, Frame r s i j a b :=
  frame_next F.rs (fun t => by subst i; have := F.left; omega)
    (fun t => by subst i; have := F.right; omega)

theorem Ten.hard (T : Ten A) (F : Split A r s) (z : Xi A i=0) :
    11≤dues A i := by
  have p := T.blank z
  by_cases q : 11≤dues A i
  · exact q
  obtain ⟨j,a,b,f⟩ := F.frame z
  obtain ⟨x,k⟩ := T.alone F z (by omega)
  have := k j f.ij.symm (F.blank j f.rj f.sj)
  have := k a f.ia.symm (F.blank a f.ra f.sa)
  have := k b f.ib.symm (F.blank b f.rb f.sb)
  have := T.pay F.left z (by omega)
  have := T.third F.right
  have t := T.total; have h := sp_sum A
  rw [f.sum] at t; rw [f.sum,T.c] at h
  omega

theorem Ten.deep (T : Ten A) (F : Split A r s) (z : Xi A i=0) :
    3≤spoke A i := by
  have p := T.blank z
  by_cases q : 3≤spoke A i
  · exact q
  obtain ⟨j,a,b,f⟩ := F.frame z
  have x := F.blank j f.rj f.sj; have y := F.blank a f.ra f.sa; have w := F.blank b f.rb f.sb
  have := T.hard F z; have := T.hard F x; have := T.hard F y; have := T.hard F w
  have := T.pay F.left z (by omega)
  have := T.third F.right
  have t := T.total; have h := sp_sum A
  rw [f.sum] at t; rw [f.sum,T.c] at h
  have v := union A F.rs; rw [T.c] at v
  have := hub A f; have := T.ray (.inl F.left) z (by omega)
  have m (k) (u : Xi A k=0) : 3≤spoke A k ∨ Xij A r k=2 := by
    by_cases a : 3≤spoke A k
    · exact .inl a
    exact .inr (T.ray (.inl F.left) u (by have := T.blank u; omega))
  have := m j x; have := m a y; have := m b w; omega

end Ternary.Curlew
