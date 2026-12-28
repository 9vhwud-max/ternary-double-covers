import Ternary.OilbirdMotion

/-! Find a separating coordinate or expose a common fixed slot. -/
namespace Ternary.Oilbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


def Parallel : {j : Nat} → Sheet j → Sheet j → Prop
  | 0,_,_ => True
  | _+1,e,f => (e.1=none ↔ f.1=none) ∧ Parallel e.2 f.2

def raise (r : Motion (j+1)) := thenDo (behind r) (exchange j)

theorem elevated {r : Motion (j+1)} (h : Carries r) : Carries (raise r) :=
  compose (under h) (switch _)

def Different (e f : Sheet (j+1)) := ¬ (e.1=none ↔ f.1=none)

/-- Separate two labels with different free patterns. -/
theorem expose (e f : Sheet (j+1)) (a : ¬Parallel e f) :
    ∃ r : Motion (j+1), Carries r ∧ Different (r.tag e) (r.tag f) := by
  induction j with
  | zero => exact ⟨still 1,stay _,fun q => a ⟨q,trivial⟩⟩
  | succ j ih =>
    by_cases z : e.1=none ↔ f.1=none
    · obtain ⟨r,h,g⟩ := ih e.2 f.2 (fun b => a ⟨z,b⟩)
      exact ⟨raise r,elevated h,g⟩
    exact ⟨still _,stay _,z⟩

theorem fix_front (e f : Sheet (j+1)) (a : Parallel e f) (b : e≠f) :
    ∃ r : Motion (j+1), Carries r ∧ (r.tag e).1≠none ∧
      (r.tag f).1≠none ∧ Parallel (r.tag e).2 (r.tag f).2 := by
  induction j with
  | zero =>
    have h : e.1≠none := fun q => b (Prod.ext (q.trans (a.1.mp q).symm) (by
      change (e.2 : Unit)=f.2;exact @Subsingleton.elim Unit _ _ _))
    exact ⟨still _,stay _,h,fun q => h (a.1.mpr q),trivial⟩
  | succ j ih =>
    by_cases z : e.1=none
    · have x := a.1.mp z
      obtain ⟨r,h,u,v,t⟩ := ih e.2 f.2 a.2
        (fun g => b (Prod.ext (z.trans x.symm) g))
      exact ⟨raise r,elevated h,u,v,a.1,t⟩
    exact ⟨still _,stay _,z,fun q => z (a.1.mpr q),a.2⟩

end Ternary.Oilbird
