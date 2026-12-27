import Ternary.LyrebirdRank

/-! At equality every column carrying a singleton must be constant. -/
namespace Ternary.Lyrebird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea DawnDim CometCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem line_excludes (s t : Side) (a : Fin 3) :
    ¬(OnLine s t (.omitOne 0) ∧ OnLine s t (.omitOne 1) ∧
      OnLine s t (.omitOne 2) ∧ OnLine s t (.one a)) := by
  unfold OnLine
  cases s <;> cases t <;> rename_i u v <;> revert u v a <;> decide +kernel

theorem wide (t : Tri A j) (v : Solo A j) :
    Wide A (fun b => axis (id b) j) := by
  obtain ⟨b,hb,a,e⟩ := v
  intro x hx y hy _
  apply Classical.byContradiction
  intro no
  have g (z) (hz : z∈A) : OnLine (axis x j) (axis y j) (axis z j) :=
    Classical.byContradiction (fun n => no ⟨z,hz,n⟩)
  have u (w) : OnLine (axis x j) (axis y j) (.omitOne w) := by
    obtain ⟨c,hc,q⟩ := t w
    rw [←q];exact g _ hc
  exact line_excludes _ _ a ⟨u 0,u 1,u 2,by rw [←e];exact g _ hb⟩

theorem extra {f g : Fin d → Nat} (u : ∀ j, f j≤g j) (h : f j<g j) :
    sumI f+1≤sumI g := by
  rw [←sumI_delta j,←sumI_add]
  apply sumI_mono
  intro i
  by_cases e : i=j
  · subst i;simp;omega
  simpa [e] using u i

theorem rigid (p : FlareCut.Balanced A) (r : 0<A.length) (h : A.length≤score A+2)
    (s : Solo A j) : Flat A j := by
  have hb := bonusBound (L:=A) id r (tight p (by omega)) (fun t => p t)
  have := basic p
  apply Classical.byContradiction
  intro nf
  have v : Varies A (fun a => axis (id a) j) := by
    apply Classical.byContradiction
    intro z
    exact nf (fun x hx y hy => Classical.byContradiction (fun n => z ⟨x,hx,y,hy,n⟩))
  by_cases t : Signal A j
  · have g : 1≤DawnDim.bonus A id := by
      have w := wide (Lyrebird.tri p t) s
      have eq : (0:Nat)<(if Varies A (fun a => axis (id a) j) ∧
          Wide A (fun a => axis (id a) j) then 1 else 0) := by rw [ite_eq_left ⟨v,w⟩];decide
      unfold DawnDim.bonus
      have b := extra (f:=fun _ : Fin d => 0)
        (g:=fun i => if Varies A (fun a => axis (id a) i) ∧
          Wide A (fun a => axis (id a) i) then 1 else 0) (j:=j) (fun _ => Nat.zero_le _) eq
      rw [sumI_zero,Nat.zero_add] at b
      exact b
    omega
  have g : score A+1≤width A id := by
    apply extra (j:=j)
    · intro i
      unfold lamp
      by_cases z : Signal A i
      · rw [ite_eq_left z,ite_eq_left (varying p z)];omega
      rw [ite_eq_right z];omega
    unfold lamp
    rw [ite_eq_right t,ite_eq_left v]
    decide
  omega

end Ternary.Lyrebird
