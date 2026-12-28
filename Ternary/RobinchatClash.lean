import Ternary.SparrowhawkRival

/-! A genuine collision of labels always supplies a surviving star child. -/
namespace Ternary.Robinchat
open Lower Chart
set_option maxHeartbeats 2680000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot Sungrebe Sparrowhawk
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}
variable {b c : Box d}
open scoped Classical

/-- A pair of different labels on the same singleton set can be
brought to a conflict in the first position. -/
theorem labelled_clash {a c : Box (d+1)}
    (hu : Aligned (label a) (label c)) (hn : label a≠label c) :
    ∃ r : Motion (d+1), Stable r ∧ Clash (r.tag (label a)) (r.tag (label c)) := by
  have hs (s t : Side) (hh : admits none (lid s)=admits none (lid t))
      (he : lid s≠lid t) :
      ∃ i j, lid s=some (.one i) ∧ lid t=some (.one j) ∧ i≠j := by
    cases s <;> cases t <;> rename_i i j <;> revert hh he i j <;> decide
  induction d with
  | zero =>
    have hh : lid a.1≠lid c.1 := fun he => hn (Prod.ext he rfl)
    exact ⟨still _,idle _,hs _ _ hu.1 hh⟩
  | succ d ih =>
    by_cases he : lid a.1=lid c.1
    · have ht : label a.2≠label c.2 := fun hv => hn (Prod.ext he hv)
      obtain ⟨r,hr,hh⟩ := ih hu.2 ht
      exact ⟨_,precede hr,hh⟩
    exact ⟨still _,idle _,hs _ _ hu.1 he⟩

def Occupied (B : List (Box (d+1))) := (crop none B)≠[]

theorem singleton_used {a : Box (d+1)} {e : Sheet (d+1)} {i : Fin 3}
    (ha : a∈B) (hm : Matches e a) (hi : e.1=some (.one i)) : Occupied B := by
  have he : a.1=.one i := by simpa [hi] using hm.1
  exact List.ne_nil_of_mem (crop_mem ha none (by rw [he];exact star_one i))

theorem choose (hd : Uses B S) (hn : ¬Unique B) :
    ∃ r : Motion (d+1), Direct r ∧ Oppose ((S.map widen).map r.tag) ∧
      Occupied (B.map r.box) := by
  have ex : ∃ a∈B, ∃ c∈B, Aligned (label a) (label c) ∧ label a≠label c := by
    apply Classical.byContradiction
    intro no
    exact hn (fun a ha c hc he => Classical.byContradiction (fun ne => no ⟨a,ha,c,hc,he,ne⟩))
  obtain ⟨a,ha,c,hc,he,ne⟩ := ex
  obtain ⟨r,hr,hcl⟩ := labelled_clash he ne
  have lab (u) (hu : u∈B) : r.tag (label u)∈(S.map widen).map r.tag := by
    obtain ⟨t,ht,hm⟩ := hd u hu
    rw [normalize hm]
    exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,rfl⟩
  refine ⟨r,hr.1,⟨_,lab a ha,_,lab c hc,hcl⟩,?_⟩
  obtain ⟨i,_,hi,_⟩ := hcl
  exact singleton_used (List.mem_map.mpr ⟨a,ha,rfl⟩) (r.fits _ _ (own a)) hi

end Ternary.Robinchat
