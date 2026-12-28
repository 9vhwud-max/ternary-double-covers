import Ternary.CisticolaFrame

/-! Remove tested coordinates in any order; keep the nonpoint credit at the end. -/
namespace Ternary.Cisticola
open Lower Chart
set_option maxHeartbeats 2790000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {I J : Type} {X Y : Path I} {i : I} {u : Cut} {f : I → Fin d}
variable {Z : Path (Fin d)} {j : Fin (d+1)} {strong : Prop}

theorem descend (h : Frame L U ((j,u)::relabel (old j) Z) strong) :
    Frame (takeCut L j u) (takeCut U j u) Z strong := by
  refine ⟨take_even h.even _ _,?_,?_,fun m z => h.quiet m (lift_spark z)⟩
  · intro k a s
    exact h.pure _ (lift_free a _ _) (solo_old (take_child _ _ _) s)
  intro w e t
  have r := inherited h e t
  cases u with
  | some v => exact pay_fixed L U j v w r
  | none =>
    apply Classical.byContradiction;intro b
    rcases t with a|⟨k,v,z⟩
    · exact h.quiet a (new_spark h.even e r b)
    have s := (loss h.even j w r b).2 k z
    exact h.pure _ (lift_free v _ _) (joint_solo s)

def Ends (d n m : Nat) (strong : Prop) :=
  2^d+2*unit (0<n) ≤ n+m+1 ∧ (strong → 2^d+unit (0<n) ≤ n+m)

theorem leaf (h : Frame A M [] strong) : Ends d A.length M.length strong := by
  have q : ∀ i, ¬Solo A i := fun i => h.pure i (by simp [Free])
  have y : CheckAt A M 1 := by
    intro w t
    obtain ⟨i,m⟩ := t.resolve_left (by decide)
    exact h.keeps w (by simp [Along]) (.inr ⟨i,by simp [Free],m⟩)
  have w : unit (0<A.length)=live A := by
    unfold unit live
    split <;> split <;> omega
  unfold Ends
  rw [w]
  refine ⟨Jay.tests d _ _ h.even q y,?_⟩
  intro z
  exact (Hoopoe.all_levels d).basic A M h.even (fun i s => (q i s).elim) 0 (by decide)
    (fun x _ => h.keeps x (by simp [Along]) (.inl z))

theorem terminal {X : Path (Fin d)} (r : Valid X) (h : Frame A M X strong) :
    Ends (d-X.length) (mass id A X) (mass id M X) strong := by
  induction d with
  | zero =>
    cases X with
    | nil => rw [mass_empty,mass_empty];exact leaf h
    | cons a _ => exact Fin.elim0 a.1
  | succ d ih =>
    cases X with
    | nil => rw [mass_empty,mass_empty];exact leaf h
    | cons a X =>
      obtain ⟨i,u⟩ := a
      obtain ⟨m,t⟩ := List.nodup_cons.mp r
      obtain ⟨Y,rfl⟩ := shrink_path i m
      rw [mass_cut,mass_cut,List.length_cons,relabel_len,Nat.succ_sub_succ_eq_sub]
      exact ih (original (old_inj i) t) (descend h)

end Ternary.Cisticola
