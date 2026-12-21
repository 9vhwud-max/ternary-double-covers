import Ternary.SpanTwins
import Ternary.SpanCount
import Ternary.SpanPayClaims

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

variable {f : Fin 5 → Fin d} {r s : Fin 5} {y : Window d} {u : Box d}
  {a : Fin 6} {M : Fin 5 → Fin 5}
variable {v : Fin 5 → Fin 3} {e : Box d}

theorem panelPay (h : Peak L x b c) (w : Wheel L x b f)
    {P : Fin 5 → Nat} (pay : ∀ r, Rim.Claim L x b c (rot f r) (P r))
    {D : List (Window d)} (nd : D.Nodup) (z : ∀ y ∈ D, Purse.Hit L x y) :
    Purse.tariff235 L 1 30 30 x ≤ 480 - (8*D.length + 30*(sumI P + (spans L x b c f - 3))) := by
  have a := flex22 h w
  have p := Purse.wheel_rate h w pay nd z
  omega

private theorem shiftNew (p : NewBox x b c t f) (i : Fin 5) :
    NewBox x b c t (rot f i) := by
  apply NewBox.back (r:=0-i)
  rwa [rot_rot,show i+(0-i)=0 from (by decide +kernel : ∀ i : Fin 5, i+(0-i)=0) i,rotZero]

theorem eighteen (h : Peak L x b c) (w : Wheel L x b f)
    (conditions : ∀ r, ¬Spans L x b c (rot f r) ∧ Clear3 L x b c (rot f r) ∧
      ThinWing L x b c (rot f r)) :
    ∃ A : List (Box d), A.Nodup ∧ (∀ t ∈ A, t ∈ L ∧ Remote x t f) ∧ 18 ≤ A.length := by
  obtain ⟨D,nd,md,len⟩ := sixThin h w conditions
  obtain ⟨E,me,sep,pairs⟩ := seven h.cov h.cap h.pair h.five h.rb h.rc
  let T := fun i => (conditions i).2.2.choose
  have info (i) := (conditions i).2.2.choose_spec
  have key (i) : Key x (T i) (rot f i) := exactKey (w.spin i) (info i).choose_spec.2.2.1
  have et (i j) : E (f i) ≠ T j :=
    ((key j).old (w.spin j) (me _ (w.gold i)).2).symm
  have source (i j) : E (f i) = E (f j) → i=j :=
    fun eq => w.inj i j (Classical.byContradiction fun no =>
      sep _ _ (w.gold i) (w.gold j) no eq)
  have uniq (i j) : T i = T j → i=j :=
    fun eq => Classical.byContradiction fun no => (key i).diff (key j) no eq
  let G := fun i => [E (f i),T i]
  have ne (i j) (y : Box d) (mi : y ∈ G i) (mj : y ∈ G j) : i=j := by
    simp only [G,List.mem_cons,List.not_mem_nil,or_false] at mi mj
    rcases mi with rfl|rfl <;> rcases mj with a|a
    · exact source _ _ a
    · exact False.elim (et _ _ a)
    · exact False.elim (et _ _ a.symm)
    exact uniq _ _ a
  obtain ⟨F,nF,lF,kF⟩ := Rim.pile G (fun i => by simp [G,et i i]) ne
  have nF' : (b::c::F).Nodup := by
    simp only [List.nodup_cons,List.mem_cons,not_or]
    refine ⟨⟨h.pair.2.2.2,?_⟩,?_,nF⟩
    · intro m;obtain ⟨i,mi⟩ := kF b m;simp [G] at mi
      exact mi.elim (Ne.symm (me _ (w.gold i)).2.1) (Ne.symm ((key i).notB h.pair))
    intro m;obtain ⟨i,mi⟩ := kF c m;simp [G] at mi
    exact mi.elim (Ne.symm (me _ (w.gold i)).2.2.1) (Ne.symm ((key i).notB h.pair.swap))
  have dis (v) (mv : v ∈ D) : v ∉ b::c::F := by
    have a := (md v mv).2
    obtain ⟨j,q⟩ := a.2.2
    have z := pairs _ (w.gold j)
    simp only [List.mem_cons]
    rintro (rfl|rfl|k)
    · rw [z.1] at q;contradiction
    · rw [z.2.1] at q;contradiction
    obtain ⟨i,mi⟩ := kF v k;simp [G] at mi
    rcases mi with eq|eq
    · rw [eq,z.2.2 _ (w.gold i)] at q;contradiction
    have o := (info i).choose_spec
    exact offThin h (w.spin i) (shiftNew a i) o.2.2.1 ⟨_,o.1,o.2.1⟩ eq
  refine ⟨D ++ (b::c::F),List.nodup_append.mpr ⟨nd,nF',?_⟩,?_,?_⟩
  · rintro p mp q mq rfl;exact dis _ mp mq
  · intro v m
    rcases List.mem_append.mp m with md'|m'
    · exact ⟨(md _ md').1,(md _ md').2.1⟩
    simp only [List.mem_cons] at m'
    rcases m' with rfl|rfl|m'
    · exact ⟨(Carrier.marked.mp h.pair.2.1).1,fun i _ => at_side h.pair.2.1 i⟩
    · exact ⟨(Carrier.marked.mp h.pair.2.2.1).1,fun i _ => at_side h.pair.2.2.1 i⟩
    obtain ⟨i,mi⟩ := kF v m';simp [G] at mi
    rcases mi with rfl|rfl
    · refine ⟨(me _ (w.gold i)).1,?_⟩
      intro j out
      have a := at_side (me _ (w.gold i)).2.2.2.1 j
      unfold Chart.flip at a; rwa [axis_put_other _ _ _ _ (Ne.symm (out i))] at a
    have o := (info i).choose_spec.2.2
    have m := o.2.1 b b b (.inl rfl) (.inl rfl) (.inl rfl)
    refine ⟨(Carrier.marked.mp m).1,?_⟩
    intro j out
    have y : edge (axis (T i) j) (axis x j) ≠ 0 := fun e =>
      ((o.1 j).mp e).elim (out _) (fun q => q.elim (out _) (out _))
    unfold edge at y ⊢;omega
  change F.length = 10 at lF
  simp only [List.length_append,List.length_cons];omega

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
