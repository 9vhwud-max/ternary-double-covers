import Ternary.Wheel
import Ternary.BridgeLetters

/-! The five central lines have four other intense lines through their
common point. At each of the other two positive positions the number of
productive axes is three. -/
namespace Ternary.Active.Wheel
open Lower Chart Refine SupportCode

private theorem center : ∀ j : Fin 5, field seed j origin % 2 = 1 := by decide +kernel
private theorem rays : ∀ i j : Fin 5,
    field seed j (atCut i none) % 2 = if j=i then 1 else 0 := by decide +kernel

theorem arrows (i j : Fin 5) (ne : i ≠ j) : changes cover i j := by
  refine ⟨origin,none,by rw [bit]; exact center i,?_⟩
  rw [bit,bit,center]
  change field seed j (atCut i none) % 2 ≠ _
  rw [rays,ite_eq_right (Ne.symm ne)]; decide

theorem paths (i j : Fin 5) : Path cover i j := by
  by_cases e : i=j
  · subst j; exact .nil _
  exact .step (.nil _) (arrows i j e)

theorem block (i : Fin 5) : sumI (component cover i) = 5 := by
  have e : component cover i = fun _ => 1 := by
    funext j; exact ite_eq_left ⟨paths i j,paths j i⟩
  rw [e]; rfl

theorem five : Five cover := fun i => Nat.le_of_eq (block i)

private theorem rank_le (i j : Fin 5) : rank cover i ≤ rank cover j := by
  by_cases e : i=j
  · subst j; exact Nat.le_refl _
  exact ordered i j (arrows i j e)

set_option maxHeartbeats 4000000 in
private theorem starTable (i j : Fin 5) (u : Cut) :
    field seed j (atCut i u) % 2 = 1 →
      valAt (put (atCut i u) j none) = 0 := by
  cases u with
  | none => revert i j; decide +kernel
  | some a => revert i j a; decide +kernel

theorem service (i j : Fin 5) (u : Cut) :
    serves cover j (atCut i u) ↔ field seed j (atCut i u) % 2 = 1 := by
  constructor
  · intro h; rw [←bit]; exact h.1.1
  · intro h
    exact ⟨⟨by rw [bit]; exact h,fun k _ => rank_le j k⟩,
      none,(hits _).trans (starTable i j u h)⟩

private theorem zeros (i : Fin 5) : count cover (atCut i none) = 0 := by
  rw [hits]; revert i; decide +kernel

private theorem letters (i : Fin 5) (a : Fin 3) : count cover (atCut i (some a)) = 2 := by
  rw [hits]; revert i a; decide +kernel

private theorem degrees (i : Fin 5) (u : Cut) :
    crowd cover (atCut i u) = if u = none then 1 else if u = some 0 then 5 else 3 := by
  have v : vote cover (atCut i u) = fun j => field seed j (atCut i u) % 2 := by
    funext j
    by_cases e : field seed j (atCut i u) % 2 = 1
    · rw [e]; exact ite_eq_left ((service i j u).mpr e)
    have z : ¬ serves cover j (atCut i u) := mt (service i j u).mp e
    rw [show vote cover (atCut i u) j = 0 from ite_eq_right z]; omega
  rw [crowd,v]; clear v
  cases u with
  | none => revert i; decide +kernel
  | some a => revert i a; decide +kernel

private theorem central (i : Fin 5) : atCut i (some 0) = origin := by
  have a : axis origin i = some 0 := by revert i; decide +kernel
  unfold atCut; rw [←a,put_back]

private theorem rival_count (i : Fin 5) :
    sumI (rival cover i (atCut i none)) = 4 := by
  classical
  have e : rival cover i (atCut i none) = fun j => if j=i then 0 else 1 := by
    funext j
    have eq := (congrArg (fun n => n % 2) (bit (atCut i none) j)).trans (rays i j)
    by_cases k : j=i
    · subst j; simp [rival,eq]
    rw [ite_eq_right k]
    apply ite_eq_left
    refine ⟨paths j i,by simpa [k] using eq,some 0,?_⟩
    have s := (service i j (some 0)).mpr (by rw [central]; exact center j)
    unfold atCut at *; rw [put_twice]; exact s
  rw [e]; clear e; revert i; decide +kernel

private theorem mainLine (i : Fin 5) : serves cover i (atCut i none) :=
  (service i i none).mpr (by rw [rays,ite_eq_left rfl])

theorem pure_line (i : Fin 5) : pure cover i (atCut i none) := by
  refine ⟨⟨mainLine i,zeros i,degrees i none,rival_count i,?_⟩,
    axis_put_self _ _ _,?_⟩
  · refine ⟨none,some 1,some 2,some 0,by decide,?_⟩
    unfold atCut
    simp only [put_twice]
    exact ⟨zeros i,letters i 1,letters i 2,letters i 0,degrees i none,
      Or.inr (Or.inl ⟨degrees i (some 1),degrees i (some 2),degrees i (some 0)⟩)⟩
  intro j hj
  rw [bit,rays] at hj
  split at hj <;> grind

theorem aligned_line (i : Fin 5) : aligned cover i (atCut i none) := by
  intro u j hj
  simp only [atCut,put_twice] at hj ⊢
  rw [hits]
  exact starTable i j u ((service i j u).mp hj)

private theorem pressure12 (i : Fin 5) :
    allAt i (crowd cover) (atCut i none) = 12 := by
  have e (u : Cut) : crowd cover (put (atCut i none) i u) =
      if u = none then 1 else if u = some 0 then 5 else 3 := by
    unfold atCut; rw [put_twice]; exact degrees i u
  simp [allAt,sum4,sum3,e]

theorem intense_line (i : Fin 5) : intense cover i (atCut i none) :=
  ⟨mainLine i,by rw [pressure12]; decide,none,by
    unfold atCut; rw [put_twice]; exact ⟨zeros i,degrees i none⟩⟩

private theorem center_hot : hot cover origin = 5 := by
  have ex : (fun j => extra cover j origin) = fun _ => 1 := by
    funext j
    rw [←(same cover j origin none).1]
    exact ite_eq_left (intense_line j)
  rw [hot,ex]; rfl

private theorem contacts (i : Fin 5) : 8 ≤ allAt i (hot cover) (atCut i none) ∧
    allAt i (hot cover) (atCut i none) ≤ 12 := by
  have up (u : Cut) : hot cover (put (atCut i none) i u) ≤ crowd cover (put (atCut i none) i u) :=
    sumI_mono fun j => part cover j _
  have lo (u : Cut) : 1 ≤ hot cover (put (atCut i none) i u) := by
    apply Nat.le_trans _ (sumI_ge (fun j => extra cover j (put (atCut i none) i u)) i)
    rw [(same _ _ _ _).1,show extra cover i (atCut i none) = 1 from ite_eq_left (intense_line i)]
    exact Nat.le_refl _
  have eq : hot cover (put (atCut i none) i (some 0)) = 5 := by
    unfold atCut; rw [put_twice]; exact (congrArg _ (central i)).trans center_hot
  have := up none; have := up (some 0); have := up (some 1); have := up (some 2)
  have := lo none; have := lo (some 1); have := lo (some 2)
  have := pressure12 i
  simp only [allAt,sum4,sum3] at this ⊢
  omega

theorem cluster_line (i : Fin 5) : cluster cover (atCut i none) i := by
  obtain ⟨l,u⟩ := contacts i
  refine ⟨zeros i,degrees i none,intense_line i,rival_count i,8,
    allAt i (hot cover) (atCut i none) - 4,pressure12 i,?_⟩
  omega

theorem coexist :
    Double cover ∧ cover.length = 269 ∧ Five cover ∧
    (∀ i : Fin 5, sumI (component cover i) = 5 ∧ pure cover i (atCut i none) ∧
      cluster cover (atCut i none) i ∧ aligned cover i (atCut i none)) :=
  ⟨exact_two,size,five,fun i => ⟨block i,pure_line i,cluster_line i,aligned_line i⟩⟩

theorem early (i : Fin 5) : earlyLine cover i (atCut i none) := by
  refine ⟨intense_line i,none,?_⟩
  unfold atCut; rw [put_twice]
  refine ⟨zeros i,?_⟩
  rintro ⟨j,_,_,k,_,lt⟩
  exact Nat.not_le_of_lt lt (rank_le k j)

theorem wheel_deep (i : Fin 5) : deep cover i (atCut i none) := by
  have cen : beams cover origin = 5 := by
    have ex : (fun j => beam cover j origin) = fun _ => 1 := by
      funext j
      rw [← beam_same cover j origin none]
      exact ite_eq_left (early j)
    rw [beams,ex]; rfl
  have lo (u : Cut) : 1 ≤ beams cover (put (atCut i none) i u) := by
    apply Nat.le_trans _ (sumI_ge (fun j => beam cover j (put (atCut i none) i u)) i)
    rw [beam_same,show beam cover i (atCut i none) = 1 from ite_eq_left (early i)]
    exact Nat.le_refl _
  have eq : beams cover (put (atCut i none) i (some 0)) = 5 := by
    unfold atCut; rw [put_twice]; exact (congrArg _ (central i)).trans cen
  have := lo none; have := lo (some 1); have := lo (some 2)
  refine ⟨pure_line i,cluster_line i,?_⟩
  rw [pressure12]
  simp only [allAt,sum4,sum3]
  omega

theorem deep_aligned :
    Double cover ∧ (∀ i : Fin 5, deep cover i (atCut i none) ∧ aligned cover i (atCut i none)) :=
  ⟨exact_two,fun i => ⟨wheel_deep i,aligned_line i⟩⟩

end Ternary.Active.Wheel
