import Ternary.KiteCore
import Ternary.JadeDist

namespace Ternary.Kite
open Lower Chart DawnMix CometCore CometInd Beacon HaloAxis KiteCore
open scoped Classical
set_option maxHeartbeats 2600000
variable {d : Nat}

noncomputable def miss (b c : Box d) := if live b c then 0 else 1

theorem reflex (b : Box d) : live b b := by
  obtain ⟨t,v⟩ := JadeDist.inside b
  exact ⟨t,by simp [inter,v]⟩

theorem flip (b c : Box d) : live b c ↔ live c b := by
  unfold live inter;simp only [Nat.mul_comm]

theorem missing (A : List (Box d)) :
    total A (fun b => total A (miss b)) + 2*CometInd.edges A + A.length =
      A.length*A.length := by
  unfold CometInd.edges
  induction A with
  | nil => rfl
  | cons a A ih =>
    have u : total A (miss a)+total A (adj a) = A.length := by
      rw [←total_plus]
      have e (b) : miss a b + adj a b = 1 := by unfold miss adj;split <;> decide
      simp only [funext e,total_const,Nat.one_mul]
    have w (b : Box d) : miss b a = miss a b := by unfold miss;rw [flip b a]
    have t : miss a a = 0 := ite_eq_left (reflex a)
    simp only [total_cons,total_plus,w,t,duos,List.length_cons]
    grind

private theorem has {α : Type} {L : List α} {f : α → Nat} {a : α} (m : a ∈ L)
    (p : f a = 1) : 1 ≤ total L f := by
  induction L with
  | nil => contradiction
  | cons b L ih =>
    rw [total_cons]
    rcases List.mem_cons.mp m with rfl|u
    · omega
    have := ih u;omega

theorem inserted (b : Box (d+1)) (p : Point d) (i : Fin (d+1)) (v : Fin 3) :
    hit b (extendAt p i v) = (axis b i).hit v * hit (shrink b i) p := by
  induction d with
  | zero => rw [show i = 0 by omega];rfl
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change b.1.hit p.1 * hit b.2 (extendAt p.2 j v) =
        (axis b.2 j).hit v * (b.1.hit p.1 * hit (shrink b.2 j) p.2)
      rw [ih,Nat.mul_left_comm]

private theorem undo {α : Type} (p : Word α (d+1)) (i : Fin (d+1)) :
    extendAt (shrink p i) i (axis p i) = p := by
  induction d with
  | zero => rw [show i=0 by omega];cases p with | mk a x => cases x;rfl
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change (p.1,extendAt (shrink p.2 j) j (axis p.2 j)) = _
      rw [ih];rfl

theorem selectAt (b : Box (d+1)) (t : Point (d+1)) (i : Fin (d+1)) :
    hit b t = (axis b i).hit (axis t i)*hit (shrink b i) (shrink t i) :=
  (congrArg (hit b) (undo t i)).symm.trans (inserted _ _ _ _)

private theorem pairLive {b c : Box d} (m : live b c) :
    ∃ t, hit b t = 1 ∧ hit c t = 1 := by
  obtain ⟨t,v⟩ := m
  unfold inter at v
  rcases hitBit b t with z|z
  · simp [z] at v
  rcases hitBit c t with k|k
  · simp [k] at v
  exact ⟨t,z,k⟩

/-- A singleton on a universal vertex is common to the whole ordinary
list. Switching to a second letter cannot create another covering
occurrence: every possible partner also contains the original letter. -/
theorem hub {A : List (Box (d+1))} (p : Twice A) (i : Fin (d+1))
    {b : Box (d+1)} (hb : b ∈ A) (meet : ∀ c ∈ A, live b c)
    {v : Fin 3} (e : axis b i = .one v) : ∀ c ∈ A, axis c i = .one v := by
  have common (c) (m : c ∈ A) :
      ∃ y, (axis c i).hit v = 1 ∧ hit (shrink c i) y = 1 ∧ hit (shrink b i) y = 1 := by
    obtain ⟨t,u,w⟩ := pairLive (meet c m)
    rw [selectAt b t i,e] at u
    have j : axis t i=v := by
      apply Classical.byContradiction;intro z;simp [Side.hit,z] at u
    rw [selectAt c t i,j] at w
    rw [j] at u
    simp [Side.hit] at u
    rcases hitBit (shrink c i) (shrink t i) with z|z
    · simp [z] at w
    rw [z,Nat.mul_one] at w
    exact ⟨_,w,z,u⟩
  intro c hc
  obtain ⟨y,j,k,w⟩ := common c hc
  suffices ∀ t, (axis c i).hit t=1 → t=v by
    have a (s : Side) (x : Fin 3) (l : s.hit x=1) (g : ∀ r, s.hit r=1 → r=x) :
        s = .one x := by cases s with | one i | omitOne i => revert x i;decide
    exact a _ _ j this
  intro t ht
  apply Classical.byContradiction;intro z
  let f := fun x a => hit a (extendAt y i x)
  have low : 1 ≤ tally A (extendAt y i t) :=
    has (f:=f t) hc (by simp [f,inserted,ht,k])
  have pr (a) (m : a ∈ A) : f t a + (if a=b then 1 else 0) ≤ f v a := by
    have g := (common a m).choose_spec.1
    unfold f;rw [inserted,inserted,g,Nat.one_mul]
    by_cases eq : a=b
    · subst a;simp [e,w,Side.hit,z]
    rw [ite_eq_right eq,Nat.add_zero]
    have u (s : Side) (r : Fin 3) : s.hit r ≤ 1 := by
      cases s with | one l | omitOne l => revert r l;decide
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (hit (shrink a i) y) (u (axis a i) t)
  have h := total_le A _ _ pr
  rw [total_plus] at h
  have := has (f:=fun a => if a=b then 1 else 0) hb (by simp)
  change tally A (extendAt y i t) + _ ≤ tally A (extendAt y i v) at h
  have := p (extendAt y i t);have := p (extendAt y i v)
  omega

theorem deficitAxis {A : List (Box (d+1))} (p : Twice A) (i : Fin (d+1))
    (q : Changes A i) :
    total A (flag i) + 2*CometInd.edges A + A.length ≤ A.length*A.length := by
  have u (b) (m : b ∈ A) : flag i b ≤ total A (miss b) := by
    unfold flag
    cases w : axis b i with
    | omitOne v =>
      have z : size (.omitOne v) = 2 := by clear w;revert v;decide
      rw [z];exact Nat.zero_le _
    | one v =>
      have no : ∃ c ∈ A, ¬live b c := by
        apply Classical.byContradiction;intro a
        have y := hub p i m (fun c hc => Classical.byContradiction fun n => a ⟨c,hc,n⟩) w
        obtain ⟨_,l,hl,r,hr,_,_,ne⟩ := q
        exact ne ((y l hl).trans (y r hr).symm)
      obtain ⟨c,hc,g⟩ := no
      have z : size (.one v) = 1 := by clear w;revert v;decide
      rw [z];exact has (f:=miss b) hc (ite_eq_right g)
  have := total_le A _ _ u
  have := missing A
  omega

end Ternary.Kite
