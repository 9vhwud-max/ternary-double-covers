import Ternary.PetroniaClass

/-! Coordinate changes that preserve the defect in a chosen label. -/
namespace Ternary.Petronia
open Lower Chart
set_option maxHeartbeats 2710000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot Sungrebe Sparrowhawk Robinchat Pomarine Turnicid
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}
variable {b c : Box d}
open scoped Classical

structure Faithful (r : Motion d) : Prop where
  stable : Stable r
  lab : ∀ a, label (r.box a)=r.tag (label a)
  inj : ∀ a b, r.tag a=r.tag b → a=b
  onto : ∀ w, ∃ v, r.wd v=w

theorem identity (d : Nat) : Faithful (still d) :=
  ⟨idle _,fun _ => rfl,fun _ _ h => h,fun w => ⟨w,rfl⟩⟩

theorem raise {r : Motion (d+1)} (hr : Faithful r) :
    Faithful (thenDo (behind r) (Goldcrest.exchange d)) := by
  refine ⟨precede hr.stable,?_,?_,?_⟩
  · intro a
    change (lid (r.box a.2).1,lid a.1,label (r.box a.2).2) =
      ((r.tag (label a.2)).1,lid a.1,(r.tag (label a.2)).2)
    rw [←hr.lab]; rfl
  · intro a b h
    change ((r.tag a.2).1,a.1,(r.tag a.2).2)=((r.tag b.2).1,b.1,(r.tag b.2).2) at h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2.1 (hr.inj _ _ (Prod.ext h.1 h.2.2))
  intro w
  obtain ⟨v,hv⟩ := hr.onto w.2
  exact ⟨(v.1,w.1,v.2),Prod.ext rfl hv⟩

theorem location {a c : Box (d+1)} (hu : Aligned (label a) (label c))
    (hn : label a≠label c) :
    ∃ r : Motion (d+1), Faithful r ∧ Clash (r.tag (label a)) (r.tag (label c)) := by
  have hs (s t : Side) (hh : admits none (lid s)=admits none (lid t))
      (he : lid s≠lid t) :
      ∃ i j, lid s=some (.one i) ∧ lid t=some (.one j) ∧ i≠j := by
    cases s <;> cases t <;> rename_i i j <;> revert hh he i j <;> decide
  induction d with
  | zero =>
    have hh : lid a.1≠lid c.1 := fun he => hn (Prod.ext he rfl)
    exact ⟨still _,identity _,hs _ _ hu.1 hh⟩
  | succ d ih =>
    by_cases he : lid a.1=lid c.1
    · have ht : label a.2≠label c.2 := fun hv => hn (Prod.ext he hv)
      obtain ⟨r,hr,hh⟩ := ih hu.2 ht
      exact ⟨_,raise hr,hh⟩
    exact ⟨still _,identity _,hs _ _ hu.1 he⟩

theorem still_bad {r : Motion d} (hr : Faithful r) (hn : ¬Even (L.filter (like b))) :
    ¬Even ((L.map r.box).filter (like (r.box b))) := by
  intro h
  have he : like (r.box b) ∘ r.box = like b := by
    funext a
    simp only [Function.comp_apply,like,hr.lab]
    exact decide_eq_decide.mpr ⟨hr.inj _ _,congrArg r.tag⟩
  rw [List.filter_map,he] at h
  apply hn
  intro w
  obtain ⟨v,rfl⟩ := hr.onto w
  simpa [total,Function.comp_def,r.area] using h v

end Ternary.Petronia
