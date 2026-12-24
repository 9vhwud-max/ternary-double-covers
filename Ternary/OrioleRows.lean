import Ternary.OriolePivot

/-! Two opposite rows per distinguished column. -/
namespace Ternary.Oriole
open Lower Chart FiberPair Junco Tilia
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K : Ax} {L M : Fam} {i j k a : Nat} {x y z : W}

structure Pack (I : Ax) (L : Fam) (z : W) (s t : Nat → W) : Prop where
  partRows : ∀ i ∈ I, (part L i (z i)).Perm [s i,t i]
  diff : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → s i j ≠ t i j
  sep : Separate I L z

variable {s t : Nat → W}

theorem pack (h : Valid I L) (d : I.Nodup) (n : Normal I L) :
    ∃ z s t, Pack I L z s t := by
  obtain ⟨z,c,y⟩ := choose n h d
  have p (i : Nat) : ∃ x y, i ∈ I → part L i (z i) = [x,y] ∧
      ∀ j ∈ I, j ≠ i → x j ≠ y j := by
    by_cases a : i ∈ I
    · obtain ⟨x,y,e,f⟩ := ((Shape.complete (.inl n)) i a).pair h d a (c i a)
      exact ⟨x,y,fun _ => ⟨e,f⟩⟩
    · exact ⟨z,z,fun u => False.elim (a u)⟩
  let s i := Classical.choose (p i)
  let t i := Classical.choose (Classical.choose_spec (p i))
  have b (i) := Classical.choose_spec (Classical.choose_spec (p i))
  exact ⟨z,s,t,fun i hi => List.Perm.of_eq (b i hi).1,fun i hi => (b i hi).2,y⟩

theorem Pack.first (p : Pack I L z s t) (hi : i ∈ I) : s i ∈ L ∧ s i i = z i :=
  mem_part.mp ((p.partRows i hi).mem_iff.mpr List.mem_cons_self)

theorem Pack.second (p : Pack I L z s t) (hi : i ∈ I) : t i ∈ L ∧ t i i = z i :=
  mem_part.mp ((p.partRows i hi).mem_iff.mpr (by simp))

theorem Pack.off (p : Pack I L z s t) (hi : i ∈ I) (hj : j ∈ I) (ne : j ≠ i) :
    s i j ≠ z j ∧ t i j ≠ z j ∧ s i j ≠ t i j :=
  ⟨p.sep i hi j hj ne.symm _ (p.first hi).1 (p.first hi).2,
    p.sep i hi j hj ne.symm _ (p.second hi).1 (p.second hi).2,
    p.diff i hi j hj ne⟩

theorem Pack.all (p : Pack I L z s t) (d : I.Nodup) (u : L.length = 2*I.length) :
    L.Perm (I.flatMap (fun i => [s i,t i])) := by
  induction I generalizing L with
  | nil => simp at u;subst L;simp
  | cons i I ih =>
    obtain ⟨no,d⟩ := List.nodup_cons.mp d
    have hi : i ∈ i::I := List.mem_cons_self
    have r := p.partRows i hi
    have e : ((part L i (z i)) ++ cut L i (z i)).Perm L :=
      List.filter_append_perm _ _
    have a : Pack I (cut L i (z i)) z s t := by
      refine ⟨?_,fun j hj k hk => p.diff j (by simp [hj]) k (by simp [hk]),?_⟩
      · intro j hj
        have f : cut (part L j (z j)) i (z i) = part L j (z j) := by
          apply List.filter_eq_self.mpr
          intro w hw
          have h := mem_part.mp hw
          have b := p.sep j (by simp [hj]) i hi (by intro m;subst j;contradiction) w h.1 h.2
          simp [b]
        rw [part_cut,f];exact p.partRows j (by simp [hj])
      · exact fun j hj k hk jk w hw =>
          p.sep j (by simp [hj]) k (by simp [hk]) jk w (mem_cut.mp hw).1
    have m := len_cut L i (z i)
    have v : size L i (z i) = 2 := r.length_eq
    simp only [List.length_cons] at u
    exact e.symm.trans (r.append (ih a d (by omega)))

end Ternary.Oriole
