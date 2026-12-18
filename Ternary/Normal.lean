import Ternary.IsoDefs

/-! A cube isomorphism between normalized families acts on the six
labels by left and right composition and a common recolouring. -/
namespace Ternary.Label

private def strip (v i : Fin 3) : Box 4 :=
  (.omitOne v, .one i, .one i, .one i, ())

private def wide (x : Side) (s : S3) : Box 4 :=
  (x, .omitOne (act s 0), .omitOne (act s 1), .omitOne (act s 2), ())

private def grid := alph.flatMap fun i => alph.map fun v => (v,i)

private theorem expand_standard (a : Colour) :
    standard a =
      (grid.map fun p => strip p.1 p.2) ++
      ((perms.map fun s => wide (.one (a s)) s) ++
       (perms.map fun s => wide (.omitOne (a s)) s)) := by
  rfl

private theorem strip_mem (a : Colour) (i : Fin 3) : strip 0 i ∈ standard a := by
  have h : ∀ j : Fin 3, (0,j) ∈ grid := by decide +kernel
  rw [expand_standard]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨(0,i),h i,rfl⟩)

private theorem wide_mem (a : Colour) (s : S3) : wide (.one (a s)) s ∈ standard a := by
  rw [expand_standard]
  exact List.mem_append_right _ (List.mem_append_left _
    (List.mem_map.mpr ⟨s,mem_perms s,rfl⟩))

private theorem forms {a : Colour} {B : Box 4} (h : B ∈ standard a) :
    (∃ v i, strip v i = B) ∨ (∃ s, wide (.one (a s)) s = B) ∨
    (∃ s, wide (.omitOne (a s)) s = B) := by
  simp only [expand_standard, List.mem_append, List.mem_map] at h
  rcases h with ⟨p,_,e⟩ | ⟨s,_,e⟩ | ⟨s,_,e⟩
  · exact .inl ⟨p.1,p.2,e⟩
  · exact .inr (.inl ⟨s,e⟩)
  · exact .inr (.inr ⟨s,e⟩)

private theorem determined (s t : S3) :
    act s 0 = act t 0 → act s 1 = act t 1 → act s 2 = act t 2 → s = t := by
  cases s <;> cases t <;> decide +kernel

private theorem strip_letter (u : S3) (v i : Fin 3) (p : Fin 4) :
    letter u (entry (strip v i) p) =
      if p = 0 then .omitOne (act u v) else .one (act u i) := by
  by_cases h : p = 0 <;> simp [strip, entry, letter, h]

private theorem first {p : Fin 4} {x y z : Fin 3}
    (h : Side.omitOne z = if p = 0 then .omitOne x else .one y) : p = 0 := by
  split at h <;> first | assumption | contradiction

private theorem last {p : Fin 4} {x y z : Fin 3}
    (h : Side.one z = if p = 0 then .omitOne x else .one y) : z = y := by
  split at h <;> simp_all

/-- A strip cannot map to a wide box: that would send two tail
positions to the first position. Thus the new tail remains constant. -/
private theorem strip_image {b : Colour} {m : Move} {i : Fin 3}
    (h : m.box (strip 0 i) ∈ standard b) :
    m.p 0 = 0 ∧ act (m.u 1) i = act (m.u 2) i ∧ act (m.u 1) i = act (m.u 3) i := by
  have no (x : Side) (s : S3) (e : wide x s = m.box (strip 0 i)) : False := by
    simp only [Move.box, strip_letter, wide, Box, Word, Prod.mk.injEq] at e
    have bad : (1 : Fin 4) = 2 := m.inj ((first e.2.1).trans (first e.2.2.1).symm)
    contradiction
  rcases forms h with ⟨v,j,e⟩ | ⟨s,e⟩ | ⟨s,e⟩
  · simp only [Move.box, strip_letter] at e
    simp only [strip, Box, Word, Prod.mk.injEq] at e
    exact ⟨first e.1,(last e.2.1).symm.trans (last e.2.2.1),
      (last e.2.1).symm.trans (last e.2.2.2.1)⟩
  · exact (no _ _ e).elim
  · exact (no _ _ e).elim

private theorem wide_image {b : Colour} {s : S3} {i : Fin 3}
    (h : wide (.one i) s ∈ standard b) : b s = i := by
  rcases forms h with ⟨v,j,e⟩ | ⟨t,e⟩ | ⟨t,e⟩
  · simp [Box,Word,strip,wide] at e
  · simp only [wide, Box, Word, Prod.mk.injEq, Side.one.injEq, Side.omitOne.injEq] at e
    rw [← determined t s e.2.1 e.2.2.1 e.2.2.2.1]
    exact e.1
  · simp [Box,Word,wide] at e

private def lift (v : S3) : Fin 4 → Fin 4 :=
  Fin.cases 0 (fun i => (act v i).succ)

private theorem tail_perm (m : Move) (h : m.p 0 = 0) : ∃ v, m.p = lift v := by
  have hn (i : Fin 3) : m.p i.succ ≠ 0 :=
    fun e => Fin.succ_ne_zero i (m.inj (e.trans h.symm))
  let f (i : Fin 3) := (m.p i.succ).pred (hn i)
  have hsucc (i : Fin 3) : (f i).succ = m.p i.succ := Fin.succ_pred _ _
  obtain ⟨v,hv⟩ := as_perm f (fun i j e => by
    have ee := congrArg Fin.succ e
    rw [hsucc, hsucc] at ee
    exact Fin.succ_inj.mp (m.inj ee))
  refine ⟨v,?_⟩
  funext i
  cases i using Fin.cases with
  | zero => exact h
  | succ j =>
    change m.p j.succ = (act v j).succ
    rw [← hv, hsucc]

private theorem lift_inv (v : S3) (i : Fin 4) : lift (inv v) (lift v i) = i := by
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    change (act (inv v) (act v j)).succ = j.succ
    rw [inv_act]

private def relabel (u v w : S3) : Move where
  p := lift v
  q := lift (inv v)
  left := lift_inv v
  right := by simpa only [inv_inv] using lift_inv (inv v)
  u := fun i => if i = 0 then w else u

private theorem relabel_strip (u v w : S3) (x i : Fin 3) :
    (relabel u v w).box (strip x i) = strip (act w x) (act u i) := by
  cases v <;> rfl

private theorem relabel_wide (u v w : S3) (x : Side) (s : S3) :
    (relabel u v w).box (wide x s) =
      wide (letter w x) (comp (comp u s) v) := by
  simp only [wide, act_comp]
  cases v <;> rfl

private theorem read_move {a b : Colour} (h : Iso (standard a) (standard b)) :
    Related a b := by
  obtain ⟨m,h⟩ := h
  have send {B : Box 4} (e : B ∈ standard a) : m.box B ∈ standard b :=
    h.mem_iff.mp (List.mem_map.mpr ⟨B,e,rfl⟩)
  have hs (i) := strip_image (send (strip_mem a i))
  obtain ⟨v,hv⟩ := tail_perm m (hs 0).1
  have e₂ := determined _ _ (hs 0).2.1 (hs 1).2.1 (hs 2).2.1
  have e₃ := determined _ _ (hs 0).2.2 (hs 1).2.2 (hs 2).2.2
  have same (B : Box 4) : m.box B = (relabel (m.u 1) v (m.u 0)).box B := by
    unfold Move.box
    rw [hv,← e₂,← e₃]
    rfl
  refine ⟨m.u 1,v,m.u 0,fun s => ?_⟩
  have e := send (wide_mem a s)
  rw [same, relabel_wide] at e
  exact wide_image e

private theorem grid_perm (u w : S3) :
    (grid.map fun p => (act w p.1,act u p.2)).Perm grid := by
  cases u <;> cases w <;> decide +kernel

private theorem perm_perm (u v : S3) :
    (perms.map fun s => comp (comp u s) v).Perm perms := by
  cases u <;> cases v <;> decide +kernel

private theorem make_move {a b : Colour} (h : Related a b) :
    Iso (standard a) (standard b) := by
  obtain ⟨u,v,w,h⟩ := h
  refine ⟨relabel u v w,?_⟩
  have hp := (grid_perm u w).map (fun p => strip p.1 p.2)
  have ht := (perm_perm u v).map (fun s => wide (.one (b s)) s)
  have hf := (perm_perm u v).map (fun s => wide (.omitOne (b s)) s)
  simp only [List.map_map, Function.comp_def, h] at hp ht hf
  rw [expand_standard, expand_standard, List.map_append, List.map_append]
  simp only [List.map_map, Function.comp_def, relabel_strip, relabel_wide, letter]
  exact hp.append (ht.append hf)

/-- The equivalence of normalized double covers is exactly the
left–right permutation and recolouring relation on six-letter words. -/
theorem standard_iff (a b : Colour) : Iso (standard a) (standard b) ↔ Related a b :=
  ⟨read_move, make_move⟩

end Ternary.Label
