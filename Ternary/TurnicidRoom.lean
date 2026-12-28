import Ternary.PomarineRate

/-! Converting the five-slot group allowance into a price per actual incoming sheet. -/
namespace Ternary.Turnicid
open Lower Chart
set_option maxHeartbeats 2700000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot Sungrebe Sparrowhawk Robinchat Pomarine
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}
variable {b c : Box d}
open scoped Classical

theorem relax_eq (e : Sheet d) : Roller.relax e=widen e := by
  induction d with
  | zero => rfl
  | succ d ih =>
    apply Prod.ext _ (ih _)
    simp only [Roller.relax,widen]
    cases he : e.1 with
    | none => rfl
    | some t =>
      cases t with
      | one i => rw [star_one];rfl
      | omitOne i =>
        have hh : ∀ i, admits none (some (.omitOne i))=0 := by decide
        rw [hh];rfl

theorem simple (R : List (Sheet d)) : Roller.Simple (R.map widen) := by
  have h : @Roller.relax d = @widen d := funext relax_eq
  rw [←h]
  exact Roller.plain_list _

theorem actual (ht : Filled A M R) : Filled A M (R.map widen) := by
  intro w
  apply (ht w).imp _ id
  rintro ⟨a,ha,hw⟩
  exact ⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,larger a w hw⟩

theorem room (hs : Solid A) (hd : Drawn A (T.map widen)) (ht : Filled A M R)
    (hk : T.length+R.length≤5) (hr : R.length≤4) :
    2^d+groups A≤size A M+R.length+4 := by
  have h := Roller.almost_five d _ _ (simple T) (simple R)
    (by simpa using hk) (by simpa using hr) hs hd (fun _ h => h) (actual ht)
  rwa [List.length_map] at h

theorem grouped (hs : Even L) (hu : Unique L) (hd : Uses L T) (ht : Filled [L] M R)
    (hk : T.length+R.length≤5) (hr : R.length≤3) : Price [L] M R R.length := by
  obtain ⟨A,hp,hg,hk',_⟩ := organised hs hu hd
  have ha := active_group hp
  have hh : 2^d+Greylag.live L≤size A M+R.length+R.length := by
    by_cases h : groups A+R.length≤4
    · obtain ⟨W,hw,ht'⟩ := Roller.collect (C:=T.map widen) (A:=A) hk'
      have he : Enough W.length R R.length := ⟨fun _ => by omega,by omega,by omega⟩
      have hf := four_budget d hg (show Drawn A W from hw) (passes hp hg ht) (by omega) he
      unfold Price at hf
      omega
    have hf := room hg hk' (passes hp hg ht) hk (by omega)
    have hl : Greylag.live L≤1 := by unfold Greylag.live;split <;> decide
    omega
  have hl := hp.length_eq
  rw [flatten_count] at hl
  unfold size at hh
  rw [←hl] at hh
  simpa [Price,size,groups] using hh

end Ternary.Turnicid
