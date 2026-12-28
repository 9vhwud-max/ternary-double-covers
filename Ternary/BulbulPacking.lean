import Ternary.BulbulCompress

/-! Packing arbitrary mark rectangles and retaining a unit for a live group. -/
namespace Ternary.Bulbul
open Lower Chart
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
open DawnMix
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
variable {w : Window d}
variable {R D : List (Box d)} {U V : List (Box (d+1))} {a k : Nat}

/-- Any packing of mark rectangles inside the ordinary mark region is paid. -/
theorem packing (h : Mixed L M) (c : Clean L)
    (i : Supports D L) (p : ∀ w, hits D w≤1) :
    2^d+D.length ≤ L.length+M.length := by
  have e := even (mixed_even h)
  have g : Back L (L++M) D 0 0 := by
    intro w
    have f := mixed_charge h w
    change 1 ≤ bit L w+hits M w at f
    have t := hits_even e w
    have b := p w
    have j := i w
    rw [hits_join]
    omega
  simpa using paid e c g (blank d)

theorem has_mark (b : Box d) : ∃ w, mark w b=1 := by
  induction d with
  | zero => exact ⟨(),rfl⟩
  | succ d ih =>
    obtain ⟨w,h⟩ := ih b.2
    have one (s : Side) : ∃ i, overlap (some i) s=1 := by
      cases s <;> rename_i v <;> revert v <;> decide
    obtain ⟨v,g⟩ := one b.1
    refine ⟨(some v,w),?_⟩
    change (overlap (some v) b.1*vol w b.2)%2=1
    rw [g,Nat.one_mul]
    exact h

theorem nonempty (L : List (Box d)) (n : L≠[]) : ∃ w, 0<hits L w := by
  cases L with
  | nil => contradiction
  | cons b L =>
    obtain ⟨w,j⟩ := has_mark b
    refine ⟨w,?_⟩
    unfold hits
    rw [total_cons,j]
    omega

theorem live_price (e : Even L) (c : Clean L) (g : Back L R D 1 a) (l : a≤1) :
    2^d + D.length + live L ≤ R.length+slack L a := by
  by_cases z : L=[]
  · subst L
    have f := account e c g l (blank d)
    rw [show live ([] : List (Box d))=0 from rfl]
    omega
  obtain ⟨w,q⟩ := nonempty L z
  have p := hits_even e w
  have f := account e c g l w
  unfold price at f
  have hr : live L=1 := by simp [live,z]
  omega

end Ternary.Bulbul
