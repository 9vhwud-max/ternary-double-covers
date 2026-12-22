import Ternary.LimeNine
import Ternary.LimeRate
import Ternary.LimeCoreNine
import Ternary.LimeEnergy

/-! Mixed floors, including price gaps of one occurrence. -/
namespace Ternary.Lime
open Lower Chart DawnMix CometCore JadeDist LimeTable HaloAxis
set_option maxHeartbeats 2600000

theorem limit {D : Nat} {A M : List (Box D)} (h : Mixed A M) (s : A.length ≤ 12)
    {g : Nat} (price : A.length+M.length+g ≤ 2^D) : 4*(A.length+g) ≤ rate A.length := by
  have r := evenRate (A:=A) (fun t => by have := h t;omega) s
  have e := Nat.mul_le_mul_left 4 (demand h price)
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos D)
  rw [Nat.mul_assoc,Nat.mul_comm (rate _)]
  exact Nat.le_trans e r

theorem tenFloor {D : Nat} {A M : List (Box D)} (h : Mixed A M)
    (small : A.length ≤ 10) : 2^D ≤ A.length+M.length := by
  apply Nat.le_of_not_gt;intro bad
  have s := nine h bad
  have r := limit h (by omega) (g:=1) (by omega)
  rcases (show A.length=9 ∨ A.length=10 by omega) with e|e <;>
    rw [e] at r <;> contradiction

theorem eleven {D : Nat} {A M : List (Box D)} (h : Mixed A M)
    (bad : A.length+M.length < 2^D) : 11 ≤ A.length :=
  Nat.le_of_not_gt fun k => Nat.not_lt_of_ge (tenFloor h (by omega)) bad

theorem firstEleven (bad : ¬ ∀ D, Ordinary D) :
    ∃ d, 0 < d ∧ (∀ r, r < d+3 → Floor r) ∧
    ∃ A M : List (Box (d+3)), Tight A M ∧ 11 ≤ A.length ∧ A.length+M.length < 8*2^d := by
  obtain ⟨d,p,lo,A,M,h,b⟩ := Jade.first bad
  refine ⟨d,p,lo,A,M,h,?_,b⟩
  apply eleven h.1.1
  rw [show 2^(d+2+1)=8*2^d by rw [show d+2+1=d+3 by omega,Nat.pow_add,Nat.mul_comm]]
  exact b

theorem unitEleven {D : Nat} {A M : List (Box D)} (h : Mixed A M)
    (bad : A.length+M.length < 2^D) (s : A.length ≤ 11) :
    A.length = 11 ∧ A.length+M.length+1=2^D := by
  have a : A.length=11 := Nat.le_antisymm s (eleven h bad)
  refine ⟨a,?_⟩
  apply Classical.byContradiction;intro z
  have l := limit h (by omega) (g:=2) (by omega)
  rw [a] at l;contradiction

theorem changesEleven {d : Nat} {A M : List (Box (d+1))} (lo : KiteCore.Local A M)
    (h : Mixed A M) (bad : A.length+M.length < 2^(d+1)) (s : A.length ≤ 11) :
    d+1 ≤ 9 ∧ ∀ i, KiteCore.Changes A i := by
  have a := (unitEleven h bad s).1
  have c (i) : KiteCore.Changes A i := by
    apply Classical.byContradiction;intro q
    have z := LimeCore.chargeSmall lo h bad s
      (.inl (fun B N m u => tenFloor m (by omega))) i q
    have r := evenRate (A:=A) (fun t => by have := h t;omega) (by omega)
    rw [a] at r z
    rw [show rate 11=50 by rfl,Nat.mul_comm _ 50] at r
    have := Nat.two_pow_pos (d+1);omega
  refine ⟨?_,c⟩
  apply Nat.le_of_not_gt;intro k
  obtain ⟨i,u⟩ := KiteCore.normal h bad (by omega)
  exact u (c i)

theorem finiteDescent {d : Nat} {A M : List (Box (d+1))} (h : Mixed A M)
    (bad : A.length+M.length < 2^(d+1)) (s : A.length ≤ 11) (big : 10 ≤ d+1) :
    ∃ i v, (restrictList A i v).length+(restrictList M i v).length < 2^d ∧
      (restrictList A i v).length = 11 := by
  have f : ∃ i v, (restrictList A i v).length+(restrictList M i v).length < 2^d := by
    apply Classical.byContradiction;intro no
    have localPrice : KiteCore.Local A M := KiteCore.faces
      (fun i v => Nat.le_of_not_gt fun lt => no ⟨i,v,lt⟩)
    have := (changesEleven localPrice h bad s).1;omega
  obtain ⟨i,v,t⟩ := f
  have k : (restrictList A i v).length ≤ A.length := by
    unfold restrictList;rw [List.length_map];apply List.length_filter_le
  exact ⟨i,v,t,(unitEleven (sliceMixed h i v) t (by omega)).1⟩

theorem nineDimensionalTest (test : ∀ A M : List (Box 9), Mixed A M → A.length = 11 →
    2^9 ≤ A.length+M.length) {D : Nat} (big : 9 ≤ D) {A M : List (Box D)}
    (h : Mixed A M) (small : A.length ≤ 11) : 2^D ≤ A.length+M.length := by
  induction D with
  | zero => omega
  | succ d ih =>
    apply Nat.le_of_not_gt;intro bad
    by_cases eq : d=8
    · subst d
      exact Nat.not_lt_of_ge (test A M h (unitEleven h bad small).1) bad
    obtain ⟨i,v,t,e⟩ := finiteDescent h bad small (by omega)
    exact Nat.not_lt_of_ge (ih (by omega) (sliceMixed h i v) (by omega)) t

private def pre {d : Nat} (s : Side) (A : List (Box d)) : List (Box (d+1)) :=
  A.map (fun b => (s,b))

private theorem tallyPre {d : Nat} (s : Side) (A : List (Box d)) (x : Point (d+1)) :
    tally (pre s A) x = s.hit x.1*tally A x.2 := by
  induction A with
  | nil => exact (Nat.mul_zero _).symm
  | cons b A ih =>
    change s.hit x.1 * hit b x.2 + tally (pre s A) x =
      s.hit x.1 * (hit b x.2 + tally A x.2)
    rw [ih,Nat.mul_add]

private theorem preLen {d : Nat} (s : Side) (A : List (Box d)) :
    (pre s A).length=A.length := by unfold pre;exact List.length_map _

theorem raise {d : Nat} {A M : List (Box d)} (h : Mixed A M) :
    ∃ B N : List (Box (d+1)), Mixed B N ∧ B.length=A.length ∧ N.length=M.length+2^d := by
  refine ⟨pre (.one 0) A, pre (.one 0) M ++ pre (.omitOne 0) (Lift.partition d),?_,
    preLen _ _,by rw [List.length_append,preLen,preLen,(Lift.partition_spec d).1]⟩
  intro t
  rw [Cycle.count_join,tallyPre,tallyPre,tallyPre,(Lift.partition_spec d).2]
  by_cases r : t.1 = 0
  · simpa [Side.hit,r] using h t.2
  simp [Side.hit,r]

/-- An equivalence to a single finite mixed-cover question, not a
claim that the finite question has already been decided. -/
theorem exactTest :
    (∀ D, ∀ A M : List (Box D), Mixed A M → A.length ≤ 11 → 2^D ≤ A.length+M.length) ↔
      ¬ ∃ A M : List (Box 9), Mixed A M ∧ A.length=11 ∧ M.length=500 := by
  constructor
  · rintro p ⟨A,M,h,a,m⟩
    have := p 9 A M h (by omega);omega
  intro no D A M h s
  have t (X Y : List (Box 9)) (p : Mixed X Y) (e : X.length=11) : 2^9 ≤ X.length+Y.length := by
    apply Nat.le_of_not_gt;intro bad
    have := unitEleven p bad (by omega)
    exact no ⟨X,Y,p,e,by omega⟩
  suffices ∀ k : Nat, 9 ≤ D+k → 2^D ≤ A.length+M.length from this 9 (by omega)
  intro k
  induction k generalizing D with
  | zero => intro b;exact nineDimensionalTest t b h s
  | succ k ih =>
    intro b
    obtain ⟨B,N,u,v,w⟩ := raise h
    have e := ih (D:=D+1) (A:=B) (M:=N) u (by omega) (by omega)
    rw [Nat.pow_succ] at e;omega

end Ternary.Lime
