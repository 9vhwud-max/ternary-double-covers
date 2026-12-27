import Ternary.JayFirm

/-! Sharing one new mask between different colours and targets. -/
namespace Ternary.Jay
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def Shadow (b c : Box d) (i y : Fin d) :=
  (∃ t, axis c y=.one t) ∧ ∀ k, k≠i → k≠y → axis b k=axis c k

/-- The colour can depend on the target, but all targets draw on one list. -/
def Sponsors (A : List (Box d)) (R : Fin d → Prop) (i : Fin d) (D : List (Box d)) :=
  ∀ y, R y → Joint A i y → ∃ v, ∀ b∈A, axis b i=.omitOne v →
    (∃ t, axis b y=.one t) → ∃ c∈D, Shadow b c i y

theorem vol_eq {x : Window d} {b c : Box d}
    (h : ∀ k, overlap (axis x k) (axis b k)=overlap (axis x k) (axis c k)) :
    vol x b=vol x c := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have g : overlap x.1 b.1=overlap x.1 c.1 := h 0
    have e : vol x.2 b.2=vol x.2 c.2 := ih (fun k => h k.succ)
    simp only [vol,g,e]

theorem copy_mark {x : Window d} {b c : Box (d+1)} (e : axis x j=none)
    (s : ∃ t, axis b (old i j)=.one t) (r : Shadow b c i (old i j)) :
    oddHit x (shrink b i)=oddHit x (shrink c i) := by
  unfold oddHit
  refine congrArg (fun n => n%2) (vol_eq ?_)
  intro k
  rw [old_box,old_box]
  by_cases z : k=j
  · subst k
    obtain ⟨t,h⟩ := s
    obtain ⟨u,g⟩ := r.1
    rw [e,h,g]
    exact (by decide : ∀ a b, overlap none (.one a)=overlap none (.one b)) t u
  rw [r.2 _ (old_ne _ _) (fun w => z (old_inj _ _ _ w))]

end Ternary.Jay
