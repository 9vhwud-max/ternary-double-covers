import Ternary.HarrierRead

/-! No common depth apex: the three cuts would all have thick packets. -/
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

theorem Ring.square (D : Ring A i₀ j₀ k₀ l₀ r₀ t₀) (H : Core A)
    (c : C A 2=12) (m : C A 3=20) (e : C A 4=18) :
    Square (edge A i₀ k₀ l₀) (edge A i₀ r₀ t₀) (edge A i₀ k₀ r₀) (edge A i₀ k₀ t₀) (edge A i₀ l₀ r₀)
      (edge A i₀ l₀ t₀) := by
  refine ⟨?_,?_,fun v => (D.reading H v).unit,fun v => (D.reading H v).heavy⟩
  · rw [← H.cut_sum c m e i₀]
    apply congrArg sum3; funext v
    exact (D.reading H v).mass.symm
  · intro v
    rw [← (D.reading H v).mass]
    have q : 10=C (restrictList A i₀ v) 2 + C (restrictList A i₀ v) 0 :=
      H.tight c m e i₀ v
    omega

theorem Core.all_thick (H : Core A) (c : C A 2=12) (m : C A 3=20) (e : C A 4=18)
    (U : Loose A i₀ k₀ r₀) (q : 0<count A i₀ k₀ r₀) (v : Z) :
    3 ≤ packet A i₀ k₀ r₀ v := by
  obtain ⟨j₀,l₀,t₀,D⟩ := H.ring U
  have p := D.square H c m e
  have a := H.old ⟨D.ik,D.il,D.kl⟩ (show 0<Xij A k₀ l₀ by rw [D.left]; decide)
  have b := H.old ⟨D.ir,D.it,D.rt⟩ (show 0<Xij A r₀ t₀ by rw [D.right]; decide)
  rw [D.left] at a; rw [D.right] at b
  have f := p.thick a b (H.new ⟨D.ik,D.ir,D.kr⟩ D.zero₁)
    (H.new ⟨D.ik,D.it,D.kt⟩ D.zero₂) (H.new ⟨D.il,D.ir,D.lr⟩ D.zero₃)
    (H.new ⟨D.il,D.it,D.lt⟩ D.zero₄) v
  rw [edge_eq A ⟨D.ik,D.ir,D.kr⟩ D.zero₁] at f
  have := (H.rigid ⟨U.ij,U.ik,U.jk⟩ q).2.2.1 v
  omega

theorem Core.no_peak (H : Core A) (c : C A 2=12) (t₀ : C A 3=20) (e : C A 4=18) :
    False := by
  have z (i₀ j₀ k₀ : Fin 6) : size3 A i₀ j₀ k₀=0 := by
    unfold size3; split
    · next D =>
      by_cases a : count A i₀ j₀ k₀=0
      · exact a
      have q : 0<count A i₀ j₀ k₀ := by omega
      obtain ⟨U,_,_,p⟩ := H.rigid D q
      have r₀ : 0<count A k₀ j₀ i₀ := by unfold count; rw [cube13]; exact q
      obtain ⟨v,b⟩ := p (H.all_thick c t₀ e U.rev r₀)
      have := H.all_thick c t₀ e U q v
      omega
    · rfl
  have w := size_total A
  simp only [sumT,z,sumI_zero,t₀] at w
  omega

end Ternary.Harrier
