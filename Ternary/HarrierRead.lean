import Ternary.HarrierRing

/-! Read all six edges in the same actual cut, without choosing a new pairing. -/
namespace Ternary.Harrier
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

variable {f : Fin d → Fin d}

open Hazel Ibis
open Myrtle
variable {A : List (Box 6)} {B : List (Box 5)}

open Zinc
variable {i₀ j₀ k₀ l₀ r₀ t₀ : Fin 6}

theorem Ring.reading (D : Ring A i₀ j₀ k₀ l₀ r₀ t₀) (H : Core A) (v : Z) :
    Reading (C (restrictList A i₀ v) 2)
      (edge A i₀ k₀ l₀ v) (edge A i₀ r₀ t₀ v) (edge A i₀ k₀ r₀ v)
      (edge A i₀ k₀ t₀ v) (edge A i₀ l₀ r₀ v) (edge A i₀ l₀ t₀ v) := by
  obtain ⟨a,Ja⟩ := keep i₀ j₀ D.ij
  obtain ⟨c,Kc⟩ := keep i₀ k₀ D.ik
  obtain ⟨x,Lx⟩ := keep i₀ l₀ D.il
  obtain ⟨y,Ry⟩ := keep i₀ r₀ D.ir
  obtain ⟨z,Tz⟩ := keep i₀ t₀ D.it
  have F : FiveAxes a c x y z := ⟨separate Ja Kc D.jk,separate Ja Lx D.jl,
    separate Ja Ry D.jr,separate Ja Tz D.jt,separate Kc Lx D.kl,separate Kc Ry D.kr,
    separate Kc Tz D.kt,separate Lx Ry D.lr,separate Lx Tz D.lt,separate Ry Tz D.rt⟩
  let B := restrictList A i₀ v
  have b : ∀ p, p≠a → Xi B p=0 := by
    intro w wa; unfold B
    rcases F.all w with e|e|e|e|e
    · exact (wa e).elim
    · rw [e,← Zinc.one_eq A v D.ik Kc]; exact H.single D.centre k₀ D.jk.symm v
    · rw [e,← Zinc.one_eq A v D.il Lx]; exact H.single D.centre l₀ D.jl.symm v
    · rw [e,← Zinc.one_eq A v D.ir Ry]; exact H.single D.centre r₀ D.jr.symm v
    · rw [e,← Zinc.one_eq A v D.it Tz]; exact H.single D.centre t₀ D.jt.symm v
  have s : ∀ p, Xij B a p=0 := by
    intro p; unfold B
    rcases F.all p with e|e|e|e|e
    · simp [e,Xij]
    · rw [e,← edge_cut A ⟨D.ij,D.ik,D.jk⟩ Ja Kc]; exact H.isolated D.centre ⟨D.ij,D.ik,D.jk⟩ v
    · rw [e,← edge_cut A ⟨D.ij,D.il,D.jl⟩ Ja Lx]; exact H.isolated D.centre ⟨D.ij,D.il,D.jl⟩ v
    · rw [e,← edge_cut A ⟨D.ij,D.ir,D.jr⟩ Ja Ry]; exact H.isolated D.centre ⟨D.ij,D.ir,D.jr⟩ v
    · rw [e,← edge_cut A ⟨D.ij,D.it,D.jt⟩ Ja Tz]; exact H.isolated D.centre ⟨D.ij,D.it,D.jt⟩ v
  rw [edge_cut A ⟨D.ik,D.il,D.kl⟩ Kc Lx,edge_cut A ⟨D.ir,D.it,D.rt⟩ Ry Tz,
      edge_cut A ⟨D.ik,D.ir,D.kr⟩ Kc Ry,edge_cut A ⟨D.ik,D.it,D.kt⟩ Kc Tz,
      edge_cut A ⟨D.il,D.ir,D.lr⟩ Lx Ry,edge_cut A ⟨D.il,D.it,D.lt⟩ Lx Tz]
  have e := H.cut i₀ v
  apply F.reading (restrict_double H.double i₀ v) _ _ s b <;> dsimp only at e <;> omega

end Ternary.Harrier
